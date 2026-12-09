(in-package "ASL")

(include-book "toplevel")
(include-book "interp-mods")
(local (include-book "interp-theory"))
(acl2::set-ruler-extenders :all)

(include-book "centaur/fty/baselists" :dir :system)
(include-book "std/typed-lists/nat-listp" :dir :system)
(include-book "std/strings/decimal" :dir :system)
(defenum graph-direction-p (:read :write :branch)
  :short "Whether an access observes or writes the value recorded in a graph node.")

(defenum graph-label-p (:aslpo :asldata :aslctrl)
  :short "The ASL ordering relation that introduced an edge: program order,
data dependence, or control dependence.")

(fty::defprod graph-call-scope
  ((function identifier-p "ASL name of the invoked subprogram.")
   (id natp "Fresh invocation ID allocated on entry, including recursive calls."))
  :layout :list
  :short "Identifies the invocation that owns a local variable or synthetic return slot.")

(fty::defprod graph-node
  ((id natp "Event ID allocated from the current graph context.")
   (direction graph-direction-p "Kind of access.")
   (scope "Local accesses use the active call scope, or @(':entry') outside a call.
           Global, raw memory and synthetic exception accesses use @(':global'), @(':memory')
           and @(':exception'), respectively.")
   (identifier "Guard expression for a branch. Storage name, including a synthetic name such as @('return-0'),
                the concrete byte address for a raw memory access, or the fresh numeric location of an exception.")
   (value val "ASL value read or written. A memory access carries a bitvector of the access width."))
  :layout :list
  :short "A single storage access in the raw ASL execution graph.")

(fty::deflist graph-nodes :elt-type graph-node :true-listp t
  :short "Access events accumulated by a fragment. An event-free fragment has an empty list.")

(fty::defprod graph-edge
  ((source natp "ID of the event supplying the ordering constraint.")
   (label graph-label-p "Relation used when composing the fragments.")
   (target natp "ID of the event ordered after the source."))
  :layout :list
  :short "A labeled directed edge between two access events.")

(fty::deflist graph-edges :elt-type graph-edge :true-listp t
  :short "Ordering constraints accumulated by a fragment. A single access has no internal edges.")

(fty::defprod execution-fragment
  ((nodes graph-nodes "Events produced by this computation.")
   (edges graph-edges "Edges internal to the computation, including those added during composition.")
   (outputs acl2::nat-listp "Event IDs used as sources when this fragment is the left operand
of an ordered composition. A computation can have events and still have no outputs, as when
an ordered data composition ends in an event-free computation."))
  :short "Graph produced by evaluating an ASL subcomputation."
  :long "<p>An empty fragment has empty nodes, edges, and outputs. Parallel composition
combines both output sets. Ordered composition connects the left outputs to the right nodes
and exposes the right outputs, including an empty output set.</p>")

(fty::deflist fragment-list :elt-type execution-fragment :true-listp t
  :short "One fragment per expression, in source order. An empty list represents zero
expressions. A literal occupies its own position with an empty fragment.")

(fty::defprod graph-context
  ((memory-reads true-listp "Remaining externally supplied raw memory-read values, in replay order.
A successful read consumes the head, which must be an unsigned integer fitting its width.
Writes leave the list alone. An empty list is valid until another raw read is requested.")
   (address-ports acl2::nat-listp "Event IDs in address actuals of successful raw accesses.")
   (next-id natp "Next unused ID, initially zero. Allocating an event or entering a
subprogram advances this shared supply. Returning to the caller preserves the advanced ID."
            :default 0)
   (scope "Scope for local accesses, initially @(':entry'). Call entry installs a fresh
@(see graph-call-scope) and call exit restores the caller. Reading a pending return slot
temporarily installs its producer's scope.")
   (exception-slot acl2::maybe-natp "Fresh location of a propagating ASL exception, initially nil.
An explicit throw uses its write event ID as the location. Unmatched catches and call
unwinding forward it. A selected handler consumes it; a new throw sets a new location.")
   (return-values vallist-p "Values of pending numbered return slots, in slot order.
A syntactic tuple return supplies one entry per component. Other value returns supply one
entry, which may itself be a tuple. Call entry clears the list. Fallthrough, bare return,
and throw create no slots. A direct subprogram evaluation can leave slots pending for its
caller; ordinary call consumption or successful deferred destructuring clears them.")
   (defer-reads booleanp "One-call request, initially nil. Assignment sets it for a
direct call whose destructuring targets are all variables or discards. The call saves
and clears the flag before evaluating actuals, so nested calls consume their own results.
The assignment then reads the selected slots and skips discarded positions.")
   (return-scope "Owner of the pending return slots. The return statement saves the active
scope here so the consumer can read the slots after the caller's scope has been restored.
Initially nil; cleared on call entry and when pending slots are consumed.")
   (parts fragment-list "Scratch result of expression-list evaluation. On normal completion
there is one fragment per expression; the empty-list case sets it to nil. Call evaluation
saves the parameter parts before evaluating ordinary arguments, and a syntactic tuple
return uses the parts to write its slots. Outside these handoffs it can retain an earlier
list, including after a consumer has used it.")
   (arguments fragment-list "Ordinary actual-expression fragments staged by the caller after
evaluating both actual lists. Call entry saves them for the callee and clears this field.
A direct subprogram invocation on a fresh context has no actual-expression fragments;
its formal writes then have no incoming data edges from actuals.")
   (parameters fragment-list "Type-parameter expression fragments staged alongside arguments.
Call entry saves and clears both lists. An ASL body binds ordinary formals first, then type
parameters, using the corresponding list for each. Primitive dispatch combines the two
lists. With no type parameters this field is empty.")
   (fragment execution-fragment "Accumulated graph for the current evaluation region.
Composition saves the enclosing fragment, starts the child with an empty fragment, and
combines the two on exit. Inspect this field after top-level evaluation for the resulting graph."
             :default (make-execution-fragment)))
  :short "State threaded through the concurrent evaluator alongside the ASL result and oracle."
  :long "<p>Start an independent execution with @('initial-graph-context'). It installs the
supplied memory inputs, starts in @(':entry') with an empty fragment, and leaves the
expression-list and call handoff fields empty. The ID supply and remaining memory inputs
are shared across calls. Intermediate fragments and pending slots have the lifetimes
described below.</p>")

(define graph-edges-to ((source natp) (label graph-label-p) (nodes graph-nodes-p))
  :returns (edges graph-edges-p)
  (if (atom nodes) nil
    (cons (graph-edge source label (graph-node->id (car nodes)))
          (graph-edges-to source label (cdr nodes)))))

(define graph-cross-edges ((outputs acl2::nat-listp) (label graph-label-p) (nodes graph-nodes-p))
  :returns (edges graph-edges-p)
  (if (atom outputs) nil
    (append (graph-edges-to (car outputs) label nodes)
            (graph-cross-edges (cdr outputs) label nodes))))

(define compose-fragments ((left execution-fragment-p) label (right execution-fragment-p))
  :guard (or (null label) (graph-label-p label))
  :returns (fragment execution-fragment-p)
  (b* (((execution-fragment l) left)
       ((execution-fragment r) right))
    (make-execution-fragment
     :nodes (append l.nodes r.nodes)
     :edges (append l.edges r.edges (and label (graph-cross-edges l.outputs label r.nodes)))
     :outputs (cond ((not label) (append l.outputs r.outputs))
                    ((and (eq label :aslpo) (not r.nodes)) l.outputs)
                    (t r.outputs)))))

(define initial-graph-context ((memory-reads true-listp))
  :returns (context graph-context-p)
  (make-graph-context :memory-reads memory-reads :scope :entry :fragment (make-execution-fragment)))

(define graph-access ((dir graph-direction-p) storage (name identifier-p) (val val-p)
                      (context graph-context-p))
  :returns (new-context graph-context-p)
  (b* (((graph-context c) context)
       (id (nfix c.next-id))
       (location (if (eq storage :global) :global c.scope))
       (node (graph-node id dir location name val))
       (leaf (make-execution-fragment :nodes (list node) :outputs (list id))))
    (change-graph-context context :next-id (+ 1 id)
                          :fragment (compose-fragments c.fragment
                                                       (and (eq dir :write) :asldata)
                                                       leaf))))

(defmacro with-graph-access (dir storage name val body)
  `(let ((context (graph-access ,dir ,storage ,name ,val context))) ,body))

(define graph-exception-access ((dir graph-direction-p) (value val-p) (context graph-context-p))
  :returns (new-context graph-context-p)
  (b* (((graph-context c) context)
       (id (nfix c.next-id))
       ;; A direct eval_catchers-graph invocation may supply an external
       ;; exception value without a preceding write in this execution.
       (slot (if (eq dir :write) id (or c.exception-slot id)))
       (node (graph-node id dir :exception slot value))
       (leaf (make-execution-fragment :nodes (list node) :outputs (list id))))
    (change-graph-context context :next-id (+ 1 id)
                          :exception-slot (and (eq dir :write) slot)
                          :fragment (compose-fragments c.fragment
                                                       (if (eq dir :write) :asldata :aslpo)
                                                       leaf))))

(define graph-catch-binding ((name identifier-p) (value val-p) (context graph-context-p))
  :returns (new-context graph-context-p)
  (b* ((thrown (graph-context->fragment context))
       (context (change-graph-context context :fragment (make-execution-fragment)))
       (context (graph-exception-access :read value context))
       (context (graph-access :write :local name value context)))
    (change-graph-context context :fragment
                          (compose-fragments thrown :aslpo (graph-context->fragment context)))))

(defmacro with-exception-handler (name value body)
  `(b* ((incoming-slot (graph-context->exception-slot context))
        (context ,(if name `(graph-catch-binding ,name ,value context)
                    '(change-graph-context context :exception-slot nil)))
        ((mv result orac context) (with-graph-composition :aslpo ,body))
        (context (if (eval_result-case result
                       :ev_throwing (not result.throwdata)
                       :otherwise nil)
                     (change-graph-context context :exception-slot incoming-slot)
                   context)))
     (mv result orac context)))

(defmacro graph-throw-env (env sequential-env)
  ;; EvalSubprogram propagates the throwing configuration. EvalCall restores
  ;; the caller's locals once the exception crosses the actual call boundary.
  (declare (ignore sequential-env))
  env)

(defmacro with-handler-scope (name body)
  ;; Normal fallthrough removes the binding in the shared evaluator. A
  ;; throwing block also carries a local environment out of the handler.
  `(b* (((mv result orac context) ,body))
     (mv (eval_result-case result
           :ev_throwing (change-ev_throwing result :env (remove_local_identifier result.env ,name))
           :otherwise result)
         orac context)))

(defmacro with-scalar-return (val body)
  `(b* ((context (graph-access :write :local "return-0" ,val context))
        (context (change-graph-context context :return-values (list ,val) :return-scope (graph-context->scope context))))
     ,body))

(define graph-collection-field-nodes ((dir graph-direction-p) (base identifier-p)
                                 (fields identifierlist-p) (operand val-p)
                                 (context graph-context-p))
  :returns (new-context graph-context-p)
  :guard-hints (("Goal" :in-theory (enable identifier-p)))
  (b* (((when (atom fields)) (graph-context-fix context))
       (field (identifier-fix (car fields)))
       (lookup (get_field field operand))
       ((when (not (eval_result-case lookup :ev_normal))) (graph-context-fix context))
       (value (ev_normal->res lookup))
       (prior (graph-context->fragment context))
       (context (change-graph-context context :fragment (make-execution-fragment)))
       (context (graph-access dir :global (str::cat base "." field) value context))
       (context (change-graph-context context :fragment
                                      (compose-fragments prior nil (graph-context->fragment context)))))
    (graph-collection-field-nodes dir base (cdr fields) operand context)))

(define graph-collection-fields ((dir graph-direction-p) (base identifier-p)
                                (fields identifierlist-p) (operand val-p) (context graph-context-p))
  :short "Compose parallel field accesses with the incoming fragment."
  :long "<p>Reads select individual values from the stored record. LESetCollectionFields
labels each write with its field value from the updated record.</p>"
  :returns (new-context graph-context-p)
  (b* ((prior (graph-context->fragment context))
       (context (change-graph-context context :fragment (make-execution-fragment)))
       (context (graph-collection-field-nodes dir base fields operand context)))
    (change-graph-context context :fragment
                          (compose-fragments prior (and (eq dir :write) :asldata)
                                             (graph-context->fragment context)))))

;; Each projection reads the underlying location again as recursion walks the
;; prepared target back to its storage. Its indices and slices are already values.
(define prepared-storage-base ((lx prepared-lexpr-p))
  :returns (base (implies base (prepared-lexpr-p base)))
  (let ((desc (prepared-lexpr->desc lx)))
    (prepared-lexpr_desc-case desc
      :prle_slice desc.base
      :prle_setarray desc.base
      :prle_setfield desc.base
      :prle_setfields desc.base
      :otherwise nil))
  ///
  (defret count-of-prepared-storage-base
    (implies base (< (prepared-lexpr-count base) (prepared-lexpr-count lx)))
    :rule-classes :linear))

(define graph-prepared-read ((lx prepared-lexpr-p) (env env-p) (context graph-context-p))
  :measure (prepared-lexpr-count lx)
  :returns (new-context graph-context-p)
  (b* ((base (prepared-storage-base lx))
       ((when base) (graph-prepared-read base env context))
       (desc (prepared-lexpr->desc lx)))
    (prepared-lexpr_desc-case desc
      :prle_var (let ((look (env-find desc.name env)))
                  (env_result-case look
                    :lk_local (graph-access :read :local desc.name look.val context)
                    :lk_global (graph-access :read :global desc.name look.val context)
                    :otherwise (graph-context-fix context)))
      :prle_setcollectionfields
      (b* ((lookup (env-find-global desc.base env)))
        (eval_result-case lookup
          :ev_normal (graph-collection-fields :read desc.base desc.fields lookup.res context)
          :otherwise (graph-context-fix context)))
      :otherwise (graph-context-fix context))))

(defines graph-prepared-write
  (define graph-prepared-write ((lx prepared-lexpr-p) (env env-p) (updated env-p)
                                (rhs val-p) (context graph-context-p))
    :measure (prepared-lexpr-count lx)
    :returns (new-context graph-context-p)
    (b* ((base (prepared-storage-base lx))
         ((when base)
          (b* ((context (graph-prepared-read base env context))
               (lookup (read-prepared-lexpr updated base)))
            (eval_result-case lookup
              :ev_normal (graph-prepared-write base env updated lookup.res context)
              :otherwise context)))
         (desc (prepared-lexpr->desc lx)))
      (prepared-lexpr_desc-case desc
        :prle_var (graph-access :write (if (env_result-case (env-find desc.name env) :lk_local)
                                           :local :global)
                                desc.name rhs context)
        :prle_setcollectionfields
        (let ((record (env-find-global desc.base updated)))
          (eval_result-case record
            :ev_normal (graph-collection-fields :write desc.base desc.fields record.res context)
            :otherwise (graph-context-fix context)))
        :prle_destructuring
        (b* (((unless (val-case rhs :v_array)) (graph-context-fix context))
             (prior (graph-context->fragment context))
             (context (change-graph-context context :fragment (make-execution-fragment)))
             (context (graph-prepared-writes desc.elts (v_array->arr rhs) env
                                             (execution-fragment->outputs prior) context))
             (parts (graph-context->fragment context)))
          (change-graph-context context :fragment
                                (change-execution-fragment (compose-fragments prior nil parts)
                                                           :outputs (execution-fragment->outputs parts))))
        :otherwise (graph-context-fix context))))
  (define graph-prepared-writes ((targets prepared-lexpr-list-p) (values vallist-p)
                                 (env env-p) (outputs acl2::nat-listp) (context graph-context-p))
    :measure (prepared-lexpr-list-count targets)
    :returns (new-context graph-context-p)
    (b* (((unless (and (consp targets) (consp values))) (graph-context-fix context))
         (result (assign-prepared-lexpr env (car targets) (car values)))
         ((unless (eval_result-case result :ev_normal)) (graph-context-fix context))
         (updated (ev_normal->res result))
         (prior (graph-context->fragment context))
         (context (change-graph-context context :fragment (make-execution-fragment :outputs outputs)))
         (context (graph-prepared-write (car targets) env updated (car values) context))
         (context (change-graph-context context :fragment
                                        (compose-fragments prior :aslpo (graph-context->fragment context)))))
      (graph-prepared-writes (cdr targets) (cdr values) updated outputs context)))
  :verify-guards nil
  ///
  (verify-guards graph-prepared-write))

(defmacro with-remaining-checks (checks body)
  ;; The value is already known, but each matcher or constraint contributes
  ;; its graph and can complete abnormally.
  `(b* (((evoo-graph &) ,checks)) ,body))

(defmacro with-prepared-write (target env updated val body)
  `(b* ((preparation (graph-context->fragment context))
        (context (change-graph-context context :fragment rhs-fragment))
        (context (graph-prepared-write ,target ,env ,updated ,val context))
        (context (change-graph-context context :fragment
                                       (compose-fragments preparation :asldata
                                                          (graph-context->fragment context)))))
     ,body))

(defmacro with-graph-composition (label body)
  `(b* ((prior (graph-context->fragment context))
        (context (change-graph-context context :fragment (make-execution-fragment)))
        ((mv result orac context) ,body))
     (mv result orac (change-graph-context
                 context :fragment (compose-fragments prior ,label (graph-context->fragment context))))))

(defines graph-simple-expr
  (define graph-simple-expr ((x expr-p))
    :measure (expr-count x)
    (let ((d (expr->desc x)))
      (expr_desc-case d
        :e_call nil
        :e_atc (graph-simple-expr d.expr)
        :e_binop (and (graph-simple-expr d.arg1) (graph-simple-expr d.arg2))
        :e_unop (graph-simple-expr d.arg)
        :e_cond (and (graph-simple-expr d.test) (graph-simple-expr d.then) (graph-simple-expr d.else))
        :e_getarray (and (graph-simple-expr d.base) (graph-simple-expr d.index))
        :e_getfield (graph-simple-expr d.base)
        :e_getfields (graph-simple-expr d.base)
        :e_getitem (graph-simple-expr d.base)
        :e_pattern (graph-simple-expr d.expr)
        :e_array (and (graph-simple-expr d.length) (graph-simple-expr d.value))
        :e_record (graph-simple-fields d.fields)
        :e_tuple (graph-simple-exprs d.exprs)
        :e_slice (and (graph-simple-expr d.expr) (graph-simple-slices d.slices))
        :otherwise t)))
  (define graph-simple-fields ((x named_exprlist-p))
    :measure (named_exprlist-count x)
    (or (atom x) (and (graph-simple-expr (named_expr->expr (car x))) (graph-simple-fields (cdr x)))))
  (define graph-simple-exprs ((x exprlist-p))
    :measure (exprlist-count x)
    (or (atom x) (and (graph-simple-expr (car x)) (graph-simple-exprs (cdr x)))))
  (define graph-simple-slices ((x slicelist-p))
    :measure (slicelist-count x)
    (or (atom x)
        (and (let ((s (car x)))
               (slice-case s
                 :slice_single (graph-simple-expr s.index)
                 :slice_range (and (graph-simple-expr s.start) (graph-simple-expr s.end))
                 :slice_length (and (graph-simple-expr s.start) (graph-simple-expr s.length))
                 :slice_star (and (graph-simple-expr s.factor) (graph-simple-expr s.length))))
             (graph-simple-slices (cdr x))))))

(define graph-causal-targets ((edges graph-edges-p))
  :returns (ids acl2::nat-listp)
  (if (atom edges) nil
    (b* (((graph-edge e) (car edges))
         (rest (graph-causal-targets (cdr edges))))
      (if (eq e.label :aslpo) rest (cons e.target rest)))))

(define graph-input-edges ((label graph-label-p) (sources acl2::nat-listp) (nodes graph-nodes-p)
                            (targets acl2::nat-listp))
  :returns (edges graph-edges-p)
  (if (atom nodes) nil
    (append (graph-cross-edges sources
                               (if (member (graph-node->id (car nodes)) targets) :aslpo label)
                               (list (car nodes)))
            (graph-input-edges label sources (cdr nodes) targets))))

(defmacro with-loop-inputs (body)
  `(b* ((inputs (graph-context->fragment context))
        (context (change-graph-context context :fragment (make-execution-fragment)))
        ((mv result orac context) ,body)
        ((execution-fragment loop-fragment) (graph-context->fragment context))
        (combined (compose-fragments inputs nil loop-fragment))
        (edges (graph-input-edges :asldata (execution-fragment->outputs inputs)
                                  loop-fragment.nodes (graph-causal-targets loop-fragment.edges))))
     (mv result orac
         (change-graph-context context :fragment
           (change-execution-fragment combined :outputs loop-fragment.outputs
             :edges (append (execution-fragment->edges combined) edges))))))

(defmacro with-choice-graph (simple test value arm-output-p body)
  `(b* ((simplep ,simple)
        (guard (graph-context->fragment context))
        (id (nfix (graph-context->next-id context)))
        (context (if simplep context
                   (change-graph-context context :next-id (+ 1 id)
                     :fragment (compose-fragments guard :asldata
                                 (make-execution-fragment
                                  :nodes (list (graph-node id :branch (graph-context->scope context) ,test ,value))
                                  :outputs (list id))))))
        (decision (graph-context->fragment context))
        (context (change-graph-context context :fragment (make-execution-fragment)))
        ((mv result orac context) ,body)
        ((execution-fragment arm) (graph-context->fragment context))
        (combined (compose-fragments decision nil arm))
        (edges (graph-input-edges :aslctrl (execution-fragment->outputs decision) arm.nodes
                                   (graph-causal-targets arm.edges))))
     (mv result orac (change-graph-context context :fragment
                       (change-execution-fragment combined
                         :outputs (if (and ,arm-output-p arm.nodes) arm.outputs
                                    (execution-fragment->outputs combined))
                         :edges
                         (append (execution-fragment->edges combined) edges))))))

(defmacro with-conversion-graph (body)
  `(b* ((operand (graph-context->fragment context))
        ((mv result orac context) (with-graph-composition :asldata ,body)))
     (mv result orac (change-graph-context context :fragment
                       (change-execution-fragment (graph-context->fragment context)
                         :outputs (execution-fragment->outputs operand))))))

(defmacro with-rule-composition (label outcome body)
  ;; A short-circuit premise returns its configuration directly. Only the
  ;; stated conclusion combines the premise graphs (ASLFormal, rule macros).
  `(b* ((prior (graph-context->fragment context))
        (context (change-graph-context context :fragment (make-execution-fragment)))
        ((mv result orac context) ,body))
     (mv result orac
         (if (and (eval_result-case result :ev_normal)
                  ,(if (eq outcome :continuing)
                       '(control_flow_state-case (ev_normal->res result) :continuing)
                     t))
             (change-graph-context context :fragment
                                   (compose-fragments prior ,label (graph-context->fragment context)))
           context))))

(acl2::def-b*-binder graph-order
  :decls ((declare (ignore acl2::args)))
  :body (if (cdr acl2::forms)
            `(with-rule-composition ,@acl2::forms ,acl2::rest-expr)
          `(with-graph-composition ,(car acl2::forms) ,acl2::rest-expr)))

(define graph-for-step ((name identifier-p) (old integerp) (new integerp)
                        (context graph-context-p))
  :returns (new-context graph-context-p)
  (b* ((body (graph-context->fragment context))
       (context (change-graph-context context :fragment (make-execution-fragment)))
       (context (graph-access :read :local name (v_int old) context))
       (context (graph-access :write :local name (v_int new) context)))
    (change-graph-context context :fragment
                          (compose-fragments body :aslpo (graph-context->fragment context)))))

(define return-slot-name ((index natp))
  :returns (name identifier-p :hints (("Goal" :in-theory (enable identifier-p))))
  (concatenate 'string "return-" (str::natstr index)))

(define read-return-slots ((values vallist-p) (index natp) (scope t) (context graph-context-p))
  :returns (new-context graph-context-p)
  (b* (((when (atom values)) (graph-context-fix context))
       (caller (graph-context->scope context))
       (context (change-graph-context context :scope scope))
       (context (graph-access :read :local (return-slot-name index) (car values) context))
       (context (change-graph-context context :scope caller)))
    (read-return-slots (cdr values) (+ 1 (nfix index)) scope context)))

(define consume-return ((context graph-context-p))
  :returns (new-context graph-context-p)
  (b* (((graph-context c) context)
       ((unless (consp c.return-values)) (graph-context-fix context))
       (context (change-graph-context context :fragment (make-execution-fragment)))
       (context (read-return-slots c.return-values 0 c.return-scope context)))
    (change-graph-context context :return-values nil :return-scope nil
                          :fragment (compose-fragments c.fragment :aslpo
                                                       (graph-context->fragment context)))))

(defmacro with-consumed-return (body)
  `(with-graph-composition nil
     (b* (((mv result orac context) ,body))
       (mv result orac (consume-return context)))))

(defmacro with-call-result (defer body)
  `(b* (((mv result orac context) ,body))
     (mv result orac (if ,defer context (consume-return context)))))

(defmacro with-empty-parts (body)
  `(let ((context (change-graph-context context :parts nil))) ,body))

(define bind-formal-graphs ((names identifierlist-p) (values vallist-p)
                            (parts fragment-list-p) (context graph-context-p))
  :returns (new-context graph-context-p)
  (b* (((unless (and (consp names) (consp values))) (graph-context-fix context))
       (prior (graph-context->fragment context))
       (context (change-graph-context context :fragment
                                      (if (consp parts) (car parts) (make-execution-fragment))))
       (context (graph-access :write :local (car names) (car values) context))
       (context (change-graph-context context :fragment
                                      (compose-fragments prior :aslpo (graph-context->fragment context)))))
    (bind-formal-graphs (cdr names) (cdr values) (cdr parts) context)))

(define return-slot-names ((values vallist-p) (index natp))
  :returns (names identifierlist-p)
  (if (atom values) nil
    (cons (return-slot-name index) (return-slot-names (cdr values) (+ 1 (nfix index))))))

(defmacro with-tuple-return (values body)
  `(b* ((parts (graph-context->parts context))
        (context (change-graph-context context :fragment (make-execution-fragment)))
        (context (bind-formal-graphs (return-slot-names ,values 0) ,values parts context))
        (context (change-graph-context context :return-values ,values
                                       :return-scope (graph-context->scope context))))
     ,body))

(defmacro with-declaration-writes (names values body)
  `(with-graph-composition :asldata
     (b* ((context (bind-formal-graphs ,names ,values nil context))) ,body)))

(define simple-tuple-targets-p ((elts lexprlist-p))
  (or (atom elts)
      (and (member-eq (lexpr_desc-kind (lexpr->desc (car elts))) '(:le_var :le_discard))
           (simple-tuple-targets-p (cdr elts)))))

(define defer-call-reads-p ((target lexpr-p) (rhs expr-p))
  (b* ((desc (lexpr->desc target)))
    (and (expr_desc-case (expr->desc rhs) :e_call)
         (lexpr_desc-case desc :le_destructuring)
         (simple-tuple-targets-p (le_destructuring->elts desc)))))

(define write-call-components ((targets lexprlist-p) (values vallist-p) (slots vallist-p)
                               (singlep booleanp) (index natp) scope (env env-p)
                               (context graph-context-p))
  :returns (new-context graph-context-p)
  (b* (((unless (and (consp targets) (consp values) (consp slots))) (graph-context-fix context))
       (target (lexpr->desc (car targets)))
       (context
        (if (lexpr_desc-case target :le_var)
            (b* ((prior (graph-context->fragment context))
                 (context (change-graph-context context :fragment (make-execution-fragment)))
                 (context (read-return-slots (list (car slots)) (if singlep 0 index) scope context))
                 (name (le_var->name target))
                 (storage (if (env_result-case (env-find name env) :lk_local) :local :global))
                 (context (graph-access :write storage name (car values) context)))
              (change-graph-context context :fragment
                                    (compose-fragments prior :aslpo (graph-context->fragment context))))
          context)))
    (write-call-components (cdr targets) (cdr values) (if singlep slots (cdr slots))
                           singlep (+ 1 (nfix index)) scope env context)))

(defmacro with-assignment-graph (deferred target value env body)
  ;; Simple variable/discard targets have no preparatory evaluation effects.
  ;; For a deferred call replace the ordinary l-value instrumentation with the
  ;; slot read and write for each selected position, after semantic success.
  `(b* ((before context)
        ((mv result orac context) ,body)
        ((unless (and ,deferred (consp (graph-context->return-values before))
                      (eval_result-case result :ev_normal)
                      (val-case ,value :v_array)))
         (mv result orac context))
        (slots (graph-context->return-values before))
        (context (write-call-components
                  (le_destructuring->elts (lexpr->desc ,target)) (v_array->arr ,value)
                  slots (atom (cdr slots)) 0 (graph-context->return-scope before) ,env before)))
     (mv result orac (change-graph-context context :return-values nil :return-scope nil))))

(defmacro with-formal-graphs (names values pnames params body)
  `(b* ((context (bind-formal-graphs ,names ,values call-arguments context))
        (context (bind-formal-graphs ,pnames ,params call-parameters context)))
     (with-graph-composition :aslpo ,body)))

(defmacro with-graph-call (name body)
  `(b* ((caller (graph-context->scope context))
        (call-arguments (graph-context->arguments context))
        (call-parameters (graph-context->parameters context))
        (id (nfix (graph-context->next-id context)))
        (context (change-graph-context context :next-id (+ 1 id) :scope (graph-call-scope ,name id)
                                       :exception-slot nil :return-values nil :return-scope nil :arguments nil :parameters nil))
        ((mv result orac context) ,body))
     (mv result orac (change-graph-context context :scope caller))))

(defmacro evo_normal-graph (arg)
  `(mv (ev_normal ,arg) orac context))

(define pass-error-graph ((val eval_result-p) &optional (orac 'orac) (context 'context))
  :guard (eval_result-case val :ev_error)
  :inline t
  :enabled t
  (mv (ev_error-fix val) orac context))

(defmacro evo_error-graph (&rest args)
  `(pass-error-graph (ev_error . ,args) orac context))

(defmacro evo_throwing-graph (&rest args)
  `(mv (ev_throwing . ,args) orac context))

(defmacro evo-return-graph (arg)
  `(mv ,arg orac context))

(defmacro evtailcall-graph (call)
  `(b* (((evbind-graph res) ,call))
     (evo-return-graph res)))

(acl2::def-b*-binder evbind-graph
  :body
  `(b* (((mv ,(car acl2::args) orac context) . ,acl2::forms))
     ,acl2::rest-expr))

(acl2::def-b*-binder evbind-nonrec-graph
  :body
  `(b* (((mv ,(car acl2::args) orac context) . ,acl2::forms))
     ,acl2::rest-expr))

(acl2::def-b*-binder evo-graph
  :body
  `(b* ((evresult ,(car acl2::forms)))
     (eval_result-case evresult
       :ev_normal (b* ,(and (not (eq (car acl2::args) '&))
                           `((,(car acl2::args) evresult.res)))
                    ,acl2::rest-expr)
       :otherwise (mv (eval_result-nonnormal-fix evresult) orac context))))

(acl2::def-b*-binder evoo-graph
  :body
  `(b* (((evbind-graph evoo-graph-tmp) . ,acl2::forms)
        ((evo-graph ,(car acl2::args)) evoo-graph-tmp))
     (acl2::check-vars-not-free
      (evoo-graph-tmp)
     ,acl2::rest-expr)))

(acl2::def-b*-binder evs-graph
  :body
  `(b* (((evoo-graph cflow) ,(car acl2::forms)))
     (control_flow_state-case cflow
       :returning (evo_normal-graph
                   (mbe :logic (returning cflow.vals cflow.env)
                        :exec cflow))
       :continuing (b* ,(and (not (eq (car acl2::args) '&))
                             `((,(car acl2::args) cflow.env)))
                     ,acl2::rest-expr))))

(acl2::def-b*-binder evob-graph
  :body
  `(b* ((evresult ,(car acl2::forms)))
     (eval_result-case evresult
       :ev_normal (b* ,(and (not (eq (car acl2::args) '&))
                            `((,(car acl2::args) evresult.res)))
                    ,acl2::rest-expr)
       :ev_throwing (mv (init-backtrace
                         (ev_throwing-fix evresult)
                         (local-env->storage (env->local env))
                         pos)
                        orac context)
       :otherwise (pass-error-graph
                   (init-backtrace
                    (ev_error-fix evresult)
                    (local-env->storage (env->local env))
                    pos) orac))))


(defun add-context-return (x)
  (declare (xargs :mode :program))
  (if (atom x) x
    (case-match x
      ((':returns vals . rest)
       `(:returns (,@vals (new-context (implies (graph-context-p context) (graph-context-p new-context)))) . ,rest))
      (& (cons (add-context-return (car x)) (add-context-return (cdr x)))))))

(define graph-memory-access ((name identifier-p) (params vallist-p) (args vallist-p)
                             (env env-p) (context graph-context-p))
  :returns (mv (res func_eval_result-p) (new-context graph-context-p))
  (b* ((readp (equal name "read_memory"))
       (width-val (car params))
       (width (and (consp params) (val-case width-val :v_int) (v_int->val width-val)))
       (addr (car args))
       (context (graph-context-fix context))
       (reads (graph-context->memory-reads context))
       ((unless (and (equal (len params) 1)
                     (member width '(8 16 32 64 128))
                     (consp args)
                     (or readp (consp (cdr args)))
                     (equal (len args) (if readp 1 2))
                     (val-case addr :v_bitvector)
                     (equal (v_bitvector->len addr) 64)))
        (mv (ev_error "Malformed memory access" (list name params args) nil) context))
       ((when (and readp (not (and (consp reads) (unsigned-byte-p width (car reads))))))
        (mv (ev_error "Expected externally supplied memory read" width nil) context))
       (val (if readp (v_bitvector width (car reads)) (cadr args)))
       ((unless (and (val-case val :v_bitvector) (equal (v_bitvector->len val) width)))
        (mv (ev_error "Memory write width mismatch" val nil) context))
       (id (nfix (graph-context->next-id context)))
       (node (graph-node id (if readp :read :write) :memory (v_bitvector->val addr) val))
       (leaf (make-execution-fragment :nodes (list node) :outputs (list id)))
       (context (change-graph-context
                 context :next-id (+ 1 id) :memory-reads (if readp (cdr reads) reads)
                 :fragment (compose-fragments (graph-context->fragment context) :asldata leaf))))
    (mv (ev_normal (func_result (and readp (list val)) (env->global env))) context)))

(define parallel-actuals ((parts fragment-list-p))
  :returns (fragment execution-fragment-p)
  (if (atom parts) (make-execution-fragment)
    (compose-fragments (car parts) nil (parallel-actuals (cdr parts)))))

(defmacro with-primitive-actuals (body)
  `(b* ((inputs (parallel-actuals (append call-parameters call-arguments)))
        (context (change-graph-context
                  context :fragment (compose-fragments (graph-context->fragment context) nil inputs)))
        ((mv result orac context) ,body)
        ((unless (eval_result-case result :ev_normal)) (mv result orac context))
        (values (func_result->vals (ev_normal->res result)))
        ((unless (consp values)) (mv result orac context)))
     ;; The supported native functions and raw reads each return one value.
     (with-scalar-return (car values) (mv result orac context))))

(define graph-node-ids ((nodes graph-nodes-p))
  :returns (ids acl2::nat-listp)
  (if (atom nodes) nil
    (cons (graph-node->id (car nodes)) (graph-node-ids (cdr nodes)))))

(defmacro with-graph-memory (name params args env body)
  `(if (member-equal ,name '("read_memory" "write_memory"))
       (with-primitive-actuals
         (b* (((mv res context) (graph-memory-access ,name ,params ,args ,env context))
              (context (if (and (consp call-arguments) (eval_result-case res :ev_normal))
                           (change-graph-context context :address-ports
                             (append (graph-node-ids (execution-fragment->nodes (car call-arguments)))
                                     (graph-context->address-ports context)))
                         context)))
           (mv res orac context)))
     ,body))

;; Bound the fragment seen by each expression/statement rule. Subprogram
;; entry also allocates a scope for direct calls through the public interface.
(defun wrap-graph-evaluator-bodies (form)
  (declare (xargs :mode :program))
  (case-match form
    ((('graph-bind name val) . rest)
     (cons (list name val) (wrap-graph-evaluator-bodies rest)))
    (('define 'eval_subprogram . rest)
     (append '(define eval_subprogram) (butlast rest 1)
             (list (list 'with-graph-composition nil (list 'with-graph-call 'name (car (last rest)))))))
    (('define fn . rest)
     (if (member-eq fn '(eval_expr eval_stmt eval_call))
       (append (list 'define fn) (butlast rest 1)
             (list (append (if (eq fn 'eval_expr)
                               '(with-rule-composition nil :normal)
                             '(with-graph-composition nil))
                           (list (wrap-graph-evaluator-bodies (car (last rest)))))))
       (cons 'define (wrap-graph-evaluator-bodies (cdr form)))))
    (& (if (atom form) form
         (cons (wrap-graph-evaluator-bodies (car form))
               (wrap-graph-evaluator-bodies (cdr form)))))))

(make-event
 (b* ((form (strip-xdoc (strip-post-/// *asl-graph-interpreter-template*)))
      (fns (acl2::strip-cadrs (keep-define-forms-in-list (find-form-by-car 'defines form))))
      (subst (pair-suffixed (append '(asl-interpreter-mutual-recursion evo_normal pass-error evo_error
                                      evo_throwing evo-return evbind evbind-nonrec evoo evo
                                      evob evs evtailcall) fns) '-graph)))
   (sublis subst (add-define-formals '(((context graph-context-p) 'context))
                                    (add-context-return (wrap-graph-evaluator-bodies form))))))

(local (in-theory (disable (tau-system))))
(local (make-event
        `(in-theory (disable . ,(fgetprop 'eval_expr-graph-fn 'acl2::recursivep nil (w state))))))

(defun collect-graph-guard-lemmas (events)
  (declare (xargs :mode :program))
  (cond ((atom events) nil)
        ((and (consp (car events)) (eq (caar events) 'std::defret-mutual))
         (cons (car events) (collect-graph-guard-lemmas (cdr events))))
        (t (collect-graph-guard-lemmas (cdr events)))))

;; Instantiate the same list-length and resolved-type lemmas that discharge
;; guards in the sequential clique. Keep the graph versions local.
(local
 (make-event
  (b* ((defs (find-form-by-car 'defines *asl-interpreter-mutual-recursion-command*))
       (events (cdr (member-eq '/// defs)))
       (lemmas (collect-graph-guard-lemmas events))
       (fns (acl2::strip-cadrs (keep-define-forms-in-list defs)))
       (subst (pair-suffixed (append '(len-of-eval_expr_list resolved-p-of-resolve-ty) fns)
                             '-graph)))
    `(progn ,@(sublis subst lemmas)))))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top" :dir :system))
(local (in-theory (disable unsigned-byte-p floor mod)))

(local (in-theory (enable defer-call-reads-p)))

(verify-guards eval_expr-graph-fn
  :hints (("Goal" :do-not-induct t)))

(define eval_globals-graph ((env env-p) (decls ast-p) (context graph-context-p)
                            &key (orac 'orac))
  :short "Evaluate global initializers in declaration order, threading the graph into main."
  :long "<p>EvalGlobals orders each initializer after its predecessors. DeclareGlobal
records a write of the initialized value.</p>"
  :measure (len decls)
  :returns (mv (res env_eval_result-p) new-orac (new-context graph-context-p))
  (b* (((when (atom decls)) (mv (ev_normal (env-fix env)) orac (graph-context-fix context)))
       (decl (decl->desc (car decls)))
       ((unless (decl_desc-case decl :d_globalstorage))
        (eval_globals-graph env (cdr decls) context))
       ((global_decl d) (d_globalstorage->decl decl))
       ((unless d.initial_value)
        (mv (ev_error "TypeInferenceNeeded" decl nil) orac (graph-context-fix context)))
       ((mv result orac context)
        (with-graph-composition :aslpo
          (b* (((mv result orac context) (eval_expr-graph env d.initial_value :clk *eval_global-initial-clock*))
               (context (if (eval_result-case result :ev_normal)
                            (graph-access :write :global d.name (expr_result->val (ev_normal->res result)) context)
                          context)))
            (mv result orac context))))
       ((unless (eval_result-case result :ev_normal))
        (mv (eval_result-nonnormal-fix result) orac context))
       ((expr_result iv) (ev_normal->res result)))
    (eval_globals-graph (declare_global iv.env d.name iv.val) (cdr decls) context)))

(define eval_main-graph ((tenv static_env_global-p) (ast ast-p) (context graph-context-p)
                         &key (orac 'orac))
  :short "Initialize global storage, then run main with the same event supply and memory inputs."
  :returns (mv (result func_eval_result-p) new-orac (new-context graph-context-p))
  (b* ((env (make-env :local (empty-local-env) :global (make-global-env :static tenv)))
       ((mv initialized orac context) (eval_globals-graph env ast context))
       ((when (eval_result-case initialized :ev_throwing))
        (evo_error-graph "DE_UE: uncaught exception in global initialization" nil nil))
       ((evo-graph env) initialized)
       ((evo-graph main) (find_main tenv)))
    (with-graph-composition :aslpo
      (with-consumed-return (eval_subprogram-graph env main nil nil :clk *main-initial-clock*)))))
