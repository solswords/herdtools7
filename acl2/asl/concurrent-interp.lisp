(in-package "ASL")

(include-book "interp")
(include-book "interp-mods")
(local (include-book "interp-theory"))
(acl2::set-ruler-extenders :all)

(include-book "centaur/fty/baselists" :dir :system)
(include-book "std/typed-lists/nat-listp" :dir :system)
(defenum graph-direction-p (:read :write))
(defenum graph-label-p (:aslpo :asldata :aslctrl))

;; A scope is an entry/global/memory marker or a (function call-id) pair.
;; The identifier field holds a storage name or a concrete memory address.
(fty::defprod graph-call-scope
  ((function identifier-p) (id natp)) :layout :list)
(fty::defprod graph-node
  ((id natp) (direction graph-direction-p) scope identifier (value val))
  :layout :list)
(fty::deflist graph-nodes :elt-type graph-node :true-listp t)
(fty::defprod graph-edge
  ((source natp) (label graph-label-p) (target natp)) :layout :list)
(fty::deflist graph-edges :elt-type graph-edge :true-listp t)

(fty::defprod execution-fragment
  ((nodes graph-nodes) (edges graph-edges) (outputs acl2::nat-listp)))
(fty::defprod graph-context
  ((memory-reads true-listp) (next-id natp :default 0) scope
   (fragment execution-fragment :default (make-execution-fragment))))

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
     :outputs (if label r.outputs (append l.outputs r.outputs)))))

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

(defmacro with-prepared-write (target env val body)
  `(b* ((desc (prepared-lexpr->desc ,target))
        ((unless (prepared-lexpr_desc-case desc :prle_var)) ,body)
        (name (prle_var->name desc))
        (storage (if (env_result-case (env-find name ,env) :lk_local) :local :global)))
     (with-graph-access :write storage name ,val ,body)))

(defmacro with-graph-composition (label body)
  `(b* ((prior (graph-context->fragment context))
        (context (change-graph-context context :fragment (make-execution-fragment)))
        ((mv result orac context) ,body))
     (mv result orac (change-graph-context
                 context :fragment (compose-fragments prior ,label (graph-context->fragment context))))))

(defmacro with-graph-call (name body)
  `(b* ((caller (graph-context->scope context))
        (id (nfix (graph-context->next-id context)))
        (context (change-graph-context context :next-id (+ 1 id) :scope (graph-call-scope ,name id)))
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

(defmacro with-graph-memory (name params args env body)
  `(if (member-equal ,name '("read_memory" "write_memory"))
       (mv-let (res context) (graph-memory-access ,name ,params ,args ,env context)
         (mv res orac context))
     ,body))

;; Bound the fragment seen by each expression/statement rule. Subprogram
;; entry also allocates a scope for direct calls through the public interface.
(defun wrap-graph-evaluator-bodies (form)
  (declare (xargs :mode :program))
  (case-match form
    (('define 'eval_subprogram . rest)
     (append '(define eval_subprogram) (butlast rest 1)
             (list (list 'with-graph-call 'name (car (last rest))))))
    (('define fn . rest)
     (if (member-eq fn '(eval_expr eval_stmt))
       (append (list 'define fn) (butlast rest 1)
             (list (list 'with-graph-composition nil (car (last rest)))))
       form))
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

(verify-guards eval_expr-graph-fn
  :hints (("Goal" :do-not-induct t)))
