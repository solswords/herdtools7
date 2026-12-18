(in-package "ASL")

(include-book "concurrent-interp")

;; F declares x from a global a, then assigns x back to a.
(local
 (define graph-test-env ((revision asl1-revision-p))
   :returns (env env-p)
   (b* ((pos *dummy-position*)
        (decl (stmt (s_decl :ldk_var (ldi_var "x") nil (expr (e_var "a") pos)) pos))
        (assign (stmt (s_assign (lexpr (le_var "a") pos) (expr (e_var "x") pos)) pos))
        (fn (make-func :name "F" :subprogram_type :st_procedure :body (sb_asl (stmt (s_seq decl assign) pos))))
        (static (make-static_env_global
                 :asl1_revision revision
                 :subprograms (list (cons "F" (make-func-ses :fn fn))))))
     (make-env :global (make-global-env :static static :storage (list (cons "a" (v_int 7))))
               :local (empty-local-env)))))

(local
 (define graph-test-calls ((revision asl1-revision-p) orac)
   (b* ((env (graph-test-env revision))
        (context (initial-graph-context))
        ((mv r1 orac context) (eval_subprogram-graph env "F" nil nil :clk 5))
        ((mv r2 orac context) (eval_subprogram-graph env "F" nil nil :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case r1 :ev_normal)
              (equal r1 r2)
              (equal (graph-context->scope context) :entry)
              (equal (graph-context->next-id context) 10)
              (equal (nth 1 g.nodes) (list 2 :write '("F" 0) "x" (v_int 7)))
              (equal (nth 5 g.nodes) (list 7 :write '("F" 5) "x" (v_int 7)))
              (equal g.edges '((1 :asldata 2) (3 :asldata 4)
                               (2 :aslpo 3) (2 :aslpo 4)
                               (6 :asldata 7) (8 :asldata 9)
                               (7 :aslpo 8) (7 :aslpo 9)))
              (equal g.outputs '(4 9)))
         orac))))

(local
 (define run-graph-test-calls ((revision asl1-revision-p))
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-calls revision orac) ok))))

(assert-event (run-graph-test-calls :dev))
(assert-event (run-graph-test-calls :eac2))

(assert-event
 (b* ((addr (v_bitvector 64 0))
      (data (v_bitvector 0 0))
      (params (list (v_int 0)))
      (done (ev_normal (func_result nil (env->global (graph-test-env :dev))))))
   (and (equal (graph-memory-data "write_memory" params (list addr data) done) data)
        (not (graph-memory-data "write_memory" params (list addr (v_bitvector 1 0)) done))
        (not (graph-memory-data "read_memory" params (list addr) done)))))

;; A matching first constraint determines the Boolean, but the remaining
;; constraints still consume an oracle entry and report the unbound variable.
(local
 (define check-eager-constraints (orac)
   (b* ((env (graph-test-env :dev))
        (pos *dummy-position*)
        (arb (expr (e_arbitrary (ty (t_int (unconstrained)) pos)) pos))
        (constraints (list (constraint_exact (int-literal-expr 1))
                           (constraint_exact arb)
                           (constraint_exact (expr (e_var "absent") pos))))
        (orac (acl2::update-oracle-mode 3 orac))
        (orac (acl2::update-oracle-st '(42 19) orac))
        ((mv res orac) (check_int_constraints env 1 constraints :clk 10)))
     (mv (and (eval_result-case res :ev_error)
              (equal (ev_error->desc res) "Variable not found")
              (equal (acl2::oracle-st orac) '(19)))
         orac))))
(local (define run-eager-constraints ()
         (with-local-stobj orac
           (mv-let (ok orac) (check-eager-constraints orac) ok))))
(assert-event (run-eager-constraints))

;; A constant read body supplies the event data and leaves the oracle untouched.
;; Width 24 exercises an access outside Herd's machine-size enumeration.
(local
 (define graph-test-memory-call (orac)
   (b* ((ty (ty (t_bool) *dummy-position*))
        (fn (make-func :name "read_memory" :subprogram_type :st_function
                       :parameters (list (maybe-typed_identifier "N" ty))
                       :args (list (typed_identifier "addr" ty))
                       :body (sb_asl (stmt (s_return (expr (e_literal (l_bitvector 24 7)) *dummy-position*))
                                           *dummy-position*))))
        (static (make-static_env_global
                 :asl1_revision :dev
                 :subprograms (list (cons "read_memory" (make-func-ses :fn fn)))))
        (env (make-env :global (make-global-env :static static) :local (empty-local-env)))
        (orac (acl2::update-oracle-mode 3 orac))
        (orac (acl2::update-oracle-st '(42 19) orac))
        (context (initial-graph-context))
        ((mv result orac context)
         (eval_subprogram-graph env "read_memory" (list (v_int 24)) (list (v_bitvector 64 128))
                                :clk 4))
        (val (v_bitvector 24 7)))
     (mv (and (eval_result-case result :ev_normal)
              (equal (func_result->vals (ev_normal->res result)) (list val))
              (equal (acl2::oracle-st orac) '(42 19))
              (equal (execution-fragment->nodes (graph-context->fragment context))
                     (list (list 1 :read :memory 128 val)
                           (list 2 :write (list "read_memory" 0) "return-0" val))))
         orac))))

(local (define run-graph-test-memory-call ()
         (with-local-stobj orac
           (mv-let (ok orac) (graph-test-memory-call orac) ok))))
(assert-event (run-graph-test-memory-call))

;; The guard for a conditional expression must not capture the left operand
;; of an enclosing binary expression. A selected literal carries the guard output.
(local
 (define graph-test-conditional (orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :dev) "b" (v_bool t)))
        (a (expr (e_var "a") pos))
        (b-expr (expr (e_var "b") pos))
        (literal (expr (e_literal (l_int 1)) pos))
        (choice (expr (e_cond b-expr literal a) pos))
        (sum (expr (e_binop :add a choice) pos))
        (context (initial-graph-context))
        ((mv res orac context) (eval_expr-graph env sum :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case res :ev_normal)
              (equal (expr_result->val (ev_normal->res res)) (v_int 8))
              (equal (len g.nodes) 2)
              (not g.edges)
              (equal g.outputs '(0 1)))
         orac))))
(local (define run-graph-test-conditional ()
         (with-local-stobj orac
           (mv-let (ok orac) (graph-test-conditional orac) ok))))
(assert-event (run-graph-test-conditional))

;; The sequential result of a tuple-returning function remains a singleton
;; array. Its graph has two distinct slots; assigning only the second reads
;; that slot in the callee and writes the selected local in the caller.
(local
 (define graph-test-tuple-call ((revision asl1-revision-p) orac)
   (b* ((pos *dummy-position*)
        (two (expr (e_literal (l_int 2)) pos))
        (five (expr (e_literal (l_int 5)) pos))
        (pair (expr (e_tuple (list two five)) pos))
        (fn (make-func :name "pair" :subprogram_type :st_function
                       :body (sb_asl (stmt (s_return pair) pos))))
        (static (make-static_env_global :asl1_revision revision
                                        :subprograms (list (cons "pair" (make-func-ses :fn fn)))))
        (env (make-env :global (make-global-env :static static) :local (empty-local-env)))
        (env (declare_local_identifier env "selected" (v_int 0)))
        (rhs (expr (e_call (make-call :name "pair" :call_type :st_function)) pos))
        (target (lexpr (le_destructuring
                        (list (lexpr (le_discard) pos) (lexpr (le_var "selected") pos))) pos))
        (assign (stmt (s_assign target rhs) pos))
        ((mv seq orac) (eval_subprogram env "pair" nil nil :clk 5))
        (context (initial-graph-context))
        ((mv call-result orac called) (eval_expr-graph env rhs :clk 5))
        ((execution-fragment call-graph) (graph-context->fragment called))
        ((mv pending orac saved)
         (eval_expr-graph env rhs :clk 5 :context (change-graph-context context :defer-reads t)))
        ((execution-fragment pending-graph) (graph-context->fragment saved))
        ((mv direct orac produced) (eval_subprogram-graph env "pair" nil nil :clk 5))
        ((mv res orac context) (eval_stmt-graph env assign :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (equal direct seq)
              (eval_result-case seq :ev_normal)
              (equal (func_result->vals (ev_normal->res seq))
                     (list (v_array (list (v_int 2) (v_int 5)))))
              (eval_result-case call-result :ev_normal)
              call-graph.explicit-outputs
              call-graph.explicit-ctrl-outputs
              (equal call-graph.outputs '(3 4))
              (equal call-graph.ctrl-outputs '(3 4))
              (equal pending call-result)
              (not pending-graph.outputs)
              (not pending-graph.ctrl-outputs)
              (equal (graph-context->deferred-order saved) '(2))
              (not (graph-context->deferred-order context))
              (member-equal '(2 :aslpo 3) g.edges)
              (equal (graph-context->return-values produced) (list (v_int 2) (v_int 5)))
              (eval_result-case res :ev_normal)
              (equal g.nodes
                     (list (list 1 :write '("pair" 0) "return-0" (v_int 2))
                           (list 2 :write '("pair" 0) "return-1" (v_int 5))
                           (list 3 :read '("pair" 0) "return-1" (v_int 5))
                           (list 4 :write :entry "selected" (v_int 5))))
              (equal g.outputs '(4))
              (member-equal '(3 :asldata 4) g.edges))
         orac))))

(local
 (define run-graph-test-tuple-call ((revision asl1-revision-p))
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-tuple-call revision orac) ok))))

(assert-event (run-graph-test-tuple-call :dev))
(assert-event (run-graph-test-tuple-call :eac2))

;; Equal-valued arms distinguish the selected read by location and event ID.
;; Check the ASL control edge directly, independently of Herd's branch events.
(local
 (define graph-test-selected-arm ((take-then booleanp) orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :dev) "guard" (v_bool take-then)))
        (env (declare_local_identifier env "left" (v_int 7)))
        (env (declare_local_identifier env "right" (v_int 7)))
        (choice (expr (e_cond (expr (e_var "guard") pos)
                              (expr (e_var "left") pos)
                              (expr (e_var "right") pos)) pos))
        (context (initial-graph-context))
        ((mv res orac context) (eval_expr-graph env choice :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case res :ev_normal)
              (equal (expr_result->val (ev_normal->res res)) (v_int 7))
              (equal g.nodes (list (list 0 :read :entry "guard" (v_bool take-then))
                                   (list 1 :read :entry (if take-then "left" "right") (v_int 7))))
              (equal g.edges '((0 :aslctrl 1)))
              (equal g.ctrl-outputs '(1))
              (not g.explicit-ctrl-outputs)
              (equal g.outputs '(0 1)))
         orac))))

(local
 (define run-graph-test-selected-arm ((take-then booleanp))
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-selected-arm take-then orac) ok))))

(assert-event (run-graph-test-selected-arm t))
(assert-event (run-graph-test-selected-arm nil))

(local
 (define graph-test-checked-conversion (orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :dev) "lo" (v_int 6)))
        (env (declare_local_identifier env "hi" (v_int 8)))
        (bounds (constraint_range (expr (e_var "lo") pos) (expr (e_var "hi") pos)))
        (type (ty (t_int (wellconstrained (list bounds) (precision_full))) pos))
        (cast (expr (e_atc (expr (e_var "a") pos) type) pos))
        (context (initial-graph-context))
        ((mv res orac context) (eval_expr-graph env cast :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case res :ev_normal)
              (equal g.outputs '(0))
              (equal g.ctrl-outputs '(0))
              (acl2::set-equiv g.edges '((0 :aslpo 1) (0 :aslpo 2))))
         orac))))

(local
 (define run-graph-test-checked-conversion ()
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-checked-conversion orac) ok))))

(assert-event (run-graph-test-checked-conversion))

;; A singleton range tests the index twice, on either side of the step.
(local
 (define graph-test-for-order (orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :dev) "lo" (v_int 0)))
        (env (declare_local_identifier env "hi" (v_int 0)))
        (env (declare_local_identifier env "budget" (v_int 1)))
        (body (stmt (s_assign (lexpr (le_var "a") pos)
                              (expr (e_literal (l_int 9)) pos)) pos))
        (loop-stmt (stmt (s_for "i" (expr (e_var "lo") pos) :down
                                (expr (e_var "hi") pos) body (expr (e_var "budget") pos)) pos))
        (context (initial-graph-context))
        ((mv res orac context) (eval_stmt-graph env loop-stmt :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case res :ev_normal)
              (equal g.nodes
                     (list (list 0 :read :entry "lo" (v_int 0))
                           (list 1 :read :entry "hi" (v_int 0))
                           (list 2 :read :entry "budget" (v_int 1))
                           (list 3 :write :entry "i" (v_int 0))
                           (list 4 :read :entry "i" (v_int 0))
                           (list 5 :branch :entry '(:for "i" :down 0) (v_bool nil))
                           (list 6 :write :global "a" (v_int 9))
                           (list 7 :read :entry "i" (v_int 0))
                           (list 8 :write :entry "i" (v_int -1))
                           (list 9 :read :entry "i" (v_int -1))
                           (list 10 :branch :entry '(:for "i" :down 0) (v_bool t))))
              (acl2::set-equiv
               g.edges
               (append '((0 :asldata 3) (1 :asldata 5) (1 :asldata 10))
                       (graph-cross-edges '(2) :aslpo (nthcdr 3 g.nodes))
                       (graph-cross-edges '(3) :aslpo (nthcdr 4 g.nodes))
                       '((4 :asldata 5) (5 :aslctrl 6) (5 :aslctrl 7) (5 :aslpo 8)
                         (5 :aslctrl 9) (5 :aslpo 10) (6 :aslpo 7) (6 :aslpo 8)
                         (7 :asldata 8) (8 :aslpo 9) (8 :aslpo 10) (9 :asldata 10))))
              (equal g.outputs '(10)))
         orac))))

(local
 (define graph-test-loop-order ((whilep booleanp) orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :dev) "guard" (v_bool t)))
        (env (declare_local_identifier env "budget" (v_int 1)))
        (guard (expr (e_var "guard") pos))
        (budget (expr (e_var "budget") pos))
        (body (stmt (s_assign (lexpr (le_var "guard") pos)
                              (expr (e_literal (l_bool (not whilep))) pos)) pos))
        (loop-stmt (stmt (if whilep (s_while guard budget body)
                           (s_repeat body guard budget)) pos))
        (context (initial-graph-context))
        ((mv res orac context) (eval_stmt-graph env loop-stmt :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case res :ev_normal)
              (equal g.nodes
                     (cons (list 0 :read :entry "budget" (v_int 1))
                           (if whilep
                               (list (list 1 :read :entry "guard" (v_bool t))
                                     (list 2 :branch :entry guard (v_bool t))
                                     (list 3 :write :entry "guard" (v_bool nil))
                                     (list 4 :read :entry "guard" (v_bool nil))
                                     (list 5 :branch :entry guard (v_bool nil)))
                             (list (list 1 :write :entry "guard" (v_bool t))
                                   (list 2 :read :entry "guard" (v_bool t))
                                   (list 3 :branch :entry guard (v_bool nil))))))
              (acl2::set-equiv g.edges
                               (if whilep
                                   '((0 :aslpo 1) (0 :aslpo 2) (0 :aslpo 3) (0 :aslpo 4)
                                     (0 :aslpo 5) (1 :asldata 2) (2 :aslctrl 3) (2 :aslctrl 4)
                                     (2 :aslpo 5) (3 :aslpo 4) (3 :aslpo 5) (4 :asldata 5))
                                 '((0 :aslpo 1) (0 :aslpo 2) (0 :aslpo 3)
                                   (1 :aslpo 2) (1 :aslpo 3) (2 :asldata 3))))
              (equal g.outputs (if whilep '(5) '(3))))
         orac))))

(local
 (define run-graph-test-loops ()
   (with-local-stobj orac
     (mv-let (ok orac)
       (b* (((mv for-ok orac) (graph-test-for-order orac))
            ((mv while-ok orac) (graph-test-loop-order t orac))
            ((mv repeat-ok orac) (graph-test-loop-order nil orac)))
         (mv (and for-ok while-ok repeat-ok) orac))
       ok))))

(assert-event (run-graph-test-loops))

;; A return preserves decisions already made. A first-body repeat return
;; reaches no guard.
(local
 (define graph-test-control-return ((kind symbolp) orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :dev) "go" (v_bool t)))
        (env (declare_local_identifier env "budget" (v_int 1)))
        (guard (expr (e_var "go") pos))
        (budget (expr (e_var "budget") pos))
        (body (stmt (s_return (expr (e_var "a") pos)) pos))
        (statement (stmt (case kind
                           (:if (s_cond guard body (stmt (s_pass) pos)))
                           (:while (s_while guard budget body))
                           (otherwise (s_repeat body guard budget))) pos))
        (context (initial-graph-context))
        ((mv res orac context) (eval_stmt-graph env statement :clk 5))
        ((execution-fragment g) (graph-context->fragment context))
        (read-id (case kind (:repeat 1) (:while 3) (otherwise 2)))
        (write-id (+ 1 read-id)))
     (mv (and (eval_result-case res :ev_normal)
              (control_flow_state-case (ev_normal->res res) :returning)
              (equal g.nodes
                     (append (case kind
                               (:if (list (list 0 :read :entry "go" (v_bool t))
                                          (list 1 :branch :entry guard (v_bool t))))
                               (:while (list (list 0 :read :entry "budget" (v_int 1))
                                             (list 1 :read :entry "go" (v_bool t))
                                             (list 2 :branch :entry guard (v_bool t))))
                               (otherwise (list (list 0 :read :entry "budget" (v_int 1)))))
                             (list (list read-id :read :global "a" (v_int 7))
                                   (list write-id :write :entry "return-0" (v_int 7)))))
              (acl2::set-equiv g.edges
                               (cons (list read-id :asldata write-id)
                                     (case kind
                                       (:if '((0 :asldata 1) (1 :aslctrl 2) (1 :aslpo 3)))
                                       (:while '((0 :aslpo 1) (0 :aslpo 2) (0 :aslpo 3)
                                                 (0 :aslpo 4) (1 :asldata 2) (2 :aslctrl 3)
                                                 (2 :aslpo 4)))
                                       (otherwise '((0 :aslpo 1) (0 :aslpo 2))))))
              (equal g.outputs (list write-id)))
         orac))))

(local
 (define run-graph-test-control-return ((kind symbolp))
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-control-return kind orac) ok))))

(assert-event (run-graph-test-control-return :if))
(assert-event (run-graph-test-control-return :while))
(assert-event (run-graph-test-control-return :repeat))

;; Simple boolean choices carry the guard and any selected operand outputs.
(local
 (define graph-test-boolean-choice ((op binop-p) (lhs booleanp) orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :dev) "lhs" (v_bool lhs)))
        (env (declare_local_identifier env "rhs" (v_bool nil)))
        (expression (expr (e_binop op (expr (e_var "lhs") pos) (expr (e_var "rhs") pos)) pos))
        (context (initial-graph-context))
        ((mv res orac context) (eval_expr-graph env expression :clk 5))
        ((execution-fragment g) (graph-context->fragment context))
        (taken (if (eq op :bor) (not lhs) lhs)))
     (mv (and (eval_result-case res :ev_normal)
              (equal (expr_result->val (ev_normal->res res))
                     (v_bool (and (not taken) (not (eq op :band)))))
              (equal g.nodes (cons (list 0 :read :entry "lhs" (v_bool lhs))
                                   (and taken (list (list 1 :read :entry "rhs" (v_bool nil))))))
              (equal g.edges (and taken '((0 :aslctrl 1))))
              (equal g.outputs (if taken '(0 1) '(0))))
         orac))))

(local
 (define run-graph-test-boolean-choice ((op binop-p))
   (with-local-stobj orac
     (mv-let (ok orac)
       (b* (((mv yes orac) (graph-test-boolean-choice op t orac))
            ((mv no orac) (graph-test-boolean-choice op nil orac)))
         (mv (and yes no) orac))
       ok))))

(assert-event (run-graph-test-boolean-choice :band))
(assert-event (run-graph-test-boolean-choice :bor))
(assert-event (run-graph-test-boolean-choice :impl))

;; Two body executions with a final false test. In EvalLoop the first
;; guard controls its own body; the body orders the entire recursive tail.
(local
 (define graph-test-two-iterations (orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :dev) "n" (v_int 2)))
        (n (expr (e_var "n") pos))
        (test (expr (e_binop :gt n (expr (e_literal (l_int 0)) pos)) pos))
        (dec (expr (e_binop :sub n (expr (e_literal (l_int 1)) pos)) pos))
        (body (stmt (s_assign (lexpr (le_var "n") pos) dec) pos))
        (context (initial-graph-context))
        ((mv res orac context) (eval_stmt-graph env (stmt (s_while test nil body) pos) :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case res :ev_normal)
              (equal g.nodes
                     (list (list 0 :read :entry "n" (v_int 2))
                           (list 1 :branch :entry test (v_bool t))
                           (list 2 :read :entry "n" (v_int 2))
                           (list 3 :write :entry "n" (v_int 1))
                           (list 4 :read :entry "n" (v_int 1))
                           (list 5 :branch :entry test (v_bool t))
                           (list 6 :read :entry "n" (v_int 1))
                           (list 7 :write :entry "n" (v_int 0))
                           (list 8 :read :entry "n" (v_int 0))
                           (list 9 :branch :entry test (v_bool nil))))
              (acl2::set-equiv g.edges
                               (append '((0 :asldata 1) (1 :aslctrl 2) (1 :aslpo 3)
                                         (1 :aslctrl 4) (2 :asldata 3) (4 :asldata 5)
                                         (5 :aslctrl 6) (5 :aslpo 7) (5 :aslctrl 8)
                                         (5 :aslpo 9) (6 :asldata 7) (7 :aslpo 8)
                                         (7 :aslpo 9) (8 :asldata 9))
                                       (graph-cross-edges '(1) :aslpo (nthcdr 5 g.nodes))
                                       (graph-cross-edges '(3) :aslpo (nthcdr 4 g.nodes))))
              (equal g.outputs '(9)))
         orac))))

(local
 (define run-graph-test-two-iterations ()
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-two-iterations orac) ok))))

(assert-event (run-graph-test-two-iterations))

;; The final index test is observable even on an empty range. If the first
;; body returns instead, the initial decision remains and there is no step.
(local
 (define graph-test-for-exit ((empty booleanp) orac)
   (b* ((pos *dummy-position*)
        (start (expr (e_literal (l_int 1)) pos))
        (end (expr (e_literal (l_int (if empty 0 1))) pos))
        (body (stmt (s_return (expr (e_var "i") pos)) pos))
        (loop-stmt (stmt (s_for "i" start :up end body nil) pos))
        (context (initial-graph-context))
        ((mv res orac context) (eval_stmt-graph (graph-test-env :dev) loop-stmt :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case res :ev_normal)
              (equal (control_flow_state-case (ev_normal->res res) :continuing) empty)
              (equal g.nodes
                     (append (list (list 0 :write :entry "i" (v_int 1))
                                   (list 1 :read :entry "i" (v_int 1))
                                   (list 2 :branch :entry (list :for "i" :up (if empty 0 1)) (v_bool empty)))
                             (and (not empty)
                                  (list (list 3 :read :entry "i" (v_int 1))
                                        (list 4 :write :entry "return-0" (v_int 1))))))
              (acl2::set-equiv g.edges
                               (append (graph-cross-edges '(0) :aslpo (cdr g.nodes))
                                       '((1 :asldata 2))
                                       (and (not empty) '((2 :aslctrl 3) (2 :aslpo 4) (3 :asldata 4)))))
              (equal g.outputs (if empty '(2) '(4))))
         orac))))

(local
 (define run-graph-test-for-exit ((empty booleanp))
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-for-exit empty orac) ok))))

(assert-event (run-graph-test-for-exit t))
(assert-event (run-graph-test-for-exit nil))

(assert-event
 (b* ((left (make-execution-fragment :nodes (list (graph-node 0 :read :entry "x" (v_int 1)))
                                     :outputs '(0)))
      ((execution-fragment g) (compose-fragments left :aslpo (make-execution-fragment))))
   (and (equal g.nodes (execution-fragment->nodes left)) (not g.edges) (equal g.outputs (list 0)))))

;; Some(empty) on the right overrides the guard's output. An implicit empty
;; arm on the same conditional leaves the guard available to the consumer.
(assert-event
 (b* ((guard (make-execution-fragment :nodes (list (graph-node 0 :read :entry "b" (v_bool t)))
                                      :outputs '(0)))
      (ctx (initial-graph-context))
      (implicit (graph-context->fragment (graph-attach-inputs guard :aslctrl nil ctx)))
      (ctx (graph-set-fragment ctx (make-execution-fragment :explicit-outputs t)))
      (explicit (graph-context->fragment (graph-attach-inputs guard :aslctrl nil ctx))))
   (and (equal (execution-fragment->outputs implicit) '(0))
        (not (execution-fragment->explicit-outputs implicit))
        (not (execution-fragment->outputs explicit))
        (execution-fragment->explicit-outputs explicit))))

;; Check handler dispatch and cleanup even while full-graph comparison can
;; stop at a missing synthetic event. An unmatched catcher propagates the
;; incoming exception and graph; a named handler may update surrounding
;; storage, but its exception binding ends when the handler falls through.
(local
 (define graph-test-exception-dispatch (orac)
   (b* ((pos *dummy-position*)
        (env (graph-test-env :dev))
        (thrown (throwdata (v_record nil) "Signal"))
        (skip (catcher nil "Other" (stmt (s_unreachable) pos)))
        (update (stmt (s_assign (lexpr (le_var "a") pos) (expr (e_literal (l_int 9)) pos)) pos))
        (handler (catcher "caught" "Signal" update))
        (context (graph-access :read :global "a" (v_int 7) (initial-graph-context)))
        ((mv missed orac after-miss)
         (eval_catchers-graph env (list skip) nil thrown nil :clk 5))
        ((mv handled orac &)
         (eval_catchers-graph env (list skip handler) nil thrown nil :clk 5))
        ((unless (and (eval_result-case handled :ev_normal)
                      (control_flow_state-case (ev_normal->res handled) :continuing)))
         (mv nil orac))
        (after (continuing->env (ev_normal->res handled)))
        (global (env-find "a" after)))
     (mv (and (eval_result-case missed :ev_throwing)
              (equal (ev_throwing->throwdata missed) thrown)
              (equal (ev_throwing->env missed) env)
              (equal (graph-context->fragment after-miss) (graph-context->fragment context))
              (env_result-case (env-find "caught" after) :lk_notfound)
              (env_result-case global :lk_global)
              (equal (lk_global->val global) (v_int 9)))
         orac))))

(local
 (define run-graph-test-exception-dispatch ()
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-exception-dispatch orac) ok))))

(assert-event (run-graph-test-exception-dispatch))

;; An explicit rethrow reads the bound local and allocates a fresh location
;; even when the two exceptions have identical types and empty payloads.
(local
 (define graph-test-exception-locations (orac)
   (b* ((pos *dummy-position*)
        (payload (v_record nil))
        (env (declare_local_identifier (graph-test-env :dev) "source" payload))
        (raise (stmt (s_throw (expr (e_var "source") pos) "Signal") pos))
        (again (stmt (s_throw (expr (e_var "caught") pos) "Signal") pos))
        (handler (catcher "caught" "Signal" again))
        (statement (stmt (s_try raise (list handler) nil) pos))
        (context (initial-graph-context))
        ((mv sequential orac) (eval_stmt env statement :clk 5))
        ((mv res orac context) (eval_stmt-graph env statement :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (equal sequential res)
              (eval_result-case res :ev_throwing)
              (equal (ev_throwing->throwdata res) (throwdata payload "Signal"))
              (env_result-case (env-find "caught" (ev_throwing->env res)) :lk_notfound)
              (equal (graph-context->exception-slot context) 5)
              (equal g.nodes
                     (list (list 0 :read :entry "source" payload)
                           (list 1 :write :exception 1 payload)
                           (list 2 :read :exception 1 payload)
                           (list 3 :write :entry "caught" payload)
                           (list 4 :read :entry "caught" payload)
                           (list 5 :write :exception 5 payload)))
              (acl2::set-equiv g.edges '((0 :asldata 1) (1 :aslpo 2) (1 :aslpo 3)
                                         (2 :asldata 3) (3 :aslpo 4) (3 :aslpo 5)
                                         (4 :asldata 5)))
              (equal g.outputs '(5)))
         orac))))

(local
 (define run-graph-test-exception-locations ()
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-exception-locations orac) ok))))

(assert-event (run-graph-test-exception-locations))

;; The throwing configuration of a call propagates through its containing
;; binary expression. The callee's throw keeps its read and fresh write.
;; A throwing callee retains its actual and formal binding.
(local
 (define graph-test-throwing-operand (orac)
   (b* ((pos *dummy-position*)
        (payload (v_record nil))
        (raise (stmt (s_throw (expr (e_var "x") pos) "Signal") pos))
        (fn (make-func :name "fail" :subprogram_type :st_function
                       :args (list (typed_identifier "x" (ty (t_named "Signal") pos)))
                       :body (sb_asl raise)))
        (static (make-static_env_global :asl1_revision :dev
                                        :subprograms (list (cons "fail" (make-func-ses :fn fn)))))
        (env (make-env :global (make-global-env :static static) :local (empty-local-env)))
        (env (declare_local_identifier env "left" (v_int 7)))
        (env (declare_local_identifier env "arg" payload))
        (call (make-call :name "fail" :args (list (expr (e_var "arg") pos)) :call_type :st_function))
        (sum (expr (e_binop :add (expr (e_var "left") pos) (expr (e_call call) pos)) pos))
        (context (initial-graph-context))
        ((mv direct orac &) (eval_subprogram-graph env "fail" nil (list payload) :clk 5))
        ((mv res orac context) (eval_expr-graph env sum :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case direct :ev_throwing)
              (equal (env->local (ev_throwing->env direct)) (empty-local-env))
              (eval_result-case res :ev_throwing)
              (env_result-case (env-find "x" (ev_throwing->env res)) :lk_notfound)
              (equal (env-find "left" (ev_throwing->env res)) (lk_local (v_int 7)))
              (equal (ev_throwing->throwdata res) (throwdata payload "Signal"))
              (equal (graph-context->scope context) :entry)
              (equal (graph-context->exception-slot context) 5)
              (equal g.nodes (list (list 1 :read :entry "arg" payload)
                                   (list 3 :write '("fail" 2) "x" payload)
                                   (list 4 :read '("fail" 2) "x" payload)
                                   (list 5 :write :exception 5 payload)))
              (acl2::set-equiv g.edges '((1 :asldata 3) (3 :aslpo 4) (3 :aslpo 5) (4 :asldata 5)))
              (equal g.outputs '(5)))
         orac))))

(local
 (define run-graph-test-throwing-operand ()
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-throwing-operand orac) ok))))

(assert-event (run-graph-test-throwing-operand))

;; Index, RHS and old array are independent inputs to the write.
(local
 (define graph-test-indexed-storage ((revision asl1-revision-p) orac)
   (b* ((pos *dummy-position*)
        (env (graph-test-env revision))
        (env (declare_global env "array" (v_array (list (v_int 2)))))
        (env (declare_global env "index" (v_int 0)))
        (target (lexpr (le_setarray (lexpr (le_var "array") pos)
                                    (expr (e_var "index") pos)) pos))
        (stmt (stmt (s_assign target (expr (e_var "a") pos)) pos))
        (context (initial-graph-context))
        ((mv sequential orac) (eval_stmt env stmt :clk 20))
        ((mv result orac context) (eval_stmt-graph env stmt :clk 20))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (equal sequential result)
              (equal g.nodes
                     (if (eq revision :eac2)
                         (list (graph-node 0 :read :global "a" (v_int 7))
                               (graph-node 1 :read :global "array" (v_array (list (v_int 2))))
                               (graph-node 2 :read :global "index" (v_int 0))
                               (graph-node 3 :write :global "array" (v_array (list (v_int 7)))))
                       (list (graph-node 1 :read :global "index" (v_int 0))
                           (graph-node 0 :read :global "a" (v_int 7))
                           (graph-node 2 :read :global "array" (v_array (list (v_int 2))))
                           (graph-node 3 :write :global "array" (v_array (list (v_int 7)))))))
              (acl2::set-equiv g.edges '((1 :asldata 3) (0 :asldata 3) (2 :asldata 3)))
              (equal g.outputs '(3)))
         orac))))

(local (define run-graph-test-indexed-storage ((revision asl1-revision-p))
         (with-local-stobj orac
           (mv-let (ok orac) (graph-test-indexed-storage revision orac) ok))))
(assert-event (run-graph-test-indexed-storage :dev))
(assert-event (run-graph-test-indexed-storage :eac2))

;; In EAC2 the second target is evaluated after the first write, but both
;; writes consume the original tuple. The first write supplies only order.
(local
 (define graph-test-legacy-destructuring (orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :eac2) "x" (v_int 0)))
        (env (declare_local_identifier env "y" (v_int 0)))
        (env (declare_local_identifier env "pair" (v_array (list (v_int 1) (v_int 2)))))
        (targets (list (lexpr (le_var "x") pos) (lexpr (le_var "y") pos)))
        (stmt (stmt (s_assign (lexpr (le_destructuring targets) pos)
                              (expr (e_var "pair") pos)) pos))
        (context (initial-graph-context))
        ((mv result orac context) (eval_stmt-graph env stmt :clk 10))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case result :ev_normal)
              (acl2::set-equiv g.edges '((0 :asldata 1) (0 :asldata 2) (1 :aslpo 2))))
         orac))))

(local
 (define run-graph-test-legacy-destructuring ()
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-legacy-destructuring orac) ok))))

(assert-event (run-graph-test-legacy-destructuring))

;; Prepare both indices before overwriting i. A discard still occupies
;; a target position. Only the matching selector supplies each array write.
(local
 (define graph-test-selector-routing ((nested booleanp) orac)
   (b* ((pos *dummy-position*)
        (env (graph-test-env :dev))
        (env (declare_local_identifier env "i" (v_int 0)))
        (env (declare_local_identifier env "j" (v_int 1)))
        (arr (v_array (list (v_int 0) (v_int 0))))
        (env (declare_local_identifier env "x" arr))
        (env (declare_local_identifier env "y" arr))
        (x (lexpr (le_setarray (lexpr (le_var "x") pos) (expr (e_var "i") pos)) pos))
        (y (lexpr (le_setarray (lexpr (le_var "y") pos) (expr (e_var "j") pos)) pos))
        (i (lexpr (le_var "i") pos))
        (skip (lexpr (le_discard) pos))
        ;; Surface syntax is flat. Exercise the recursive AST directly:
        ;; ((i, (-, x[[i]])), y[[j]]) must leave j for the outer sibling.
        (inner (lexpr (le_destructuring (list skip x)) pos))
        (targets (if nested
                     (list (lexpr (le_destructuring (list i inner)) pos) y)
                   (list i skip x y)))
        (one (int-literal-expr 1))
        (two (int-literal-expr 2))
        (three (int-literal-expr 3))
        (four (int-literal-expr 4))
        (pair (expr (e_tuple (list two three)) pos))
        (values (if nested
                    (list (expr (e_tuple (list one pair)) pos) four)
                  (list one two three four)))
        (stmt (stmt (s_assign (lexpr (le_destructuring targets) pos)
                              (expr (e_tuple values) pos)) pos))
        (context (initial-graph-context))
        ((mv result orac context) (eval_stmt-graph env stmt :clk 20))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case result :ev_normal)
              (not (graph-context->parts context))
              (equal (nth 4 g.nodes)
                     (graph-node 4 :write :entry "x" (v_array (list (v_int 3) (v_int 0)))))
              (equal (nth 6 g.nodes)
                     (graph-node 6 :write :entry "y" (v_array (list (v_int 0) (v_int 4)))))
              (acl2::set-equiv g.edges
                               '((0 :aslpo 2) (1 :aslpo 2)
                                 (2 :aslpo 3) (2 :aslpo 4) (1 :aslpo 4)
                                 (0 :asldata 4) (3 :asldata 4)
                                 (4 :aslpo 5) (4 :aslpo 6)
                                 (1 :asldata 6) (5 :asldata 6))))
         orac))))

(local (define run-graph-test-selector-routing ((nested booleanp))
         (with-local-stobj orac
           (mv-let (ok orac) (graph-test-selector-routing nested orac) ok))))
(assert-event (run-graph-test-selector-routing nil))
(assert-event (run-graph-test-selector-routing t))

(local
 (define graph-test-global-initializers (orac)
   (b* ((pos *dummy-position*)
        (env (graph-test-env :dev))
        (ast (list (decl (d_globalstorage (global_decl :gdk_var "b" nil (expr (e_var "a") pos))) pos)
                   (decl (d_globalstorage (global_decl :gdk_var "c" nil (expr (e_var "b") pos))) pos)))
        ((mv sequential orac) (eval_globals env ast))
        ((mv result orac context) (eval_globals-graph env ast (initial-graph-context)))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (equal result sequential)
              (equal g.nodes (list (graph-node 0 :read :global "a" (v_int 7))
                                   (graph-node 1 :write :global "b" (v_int 7))
                                   (graph-node 2 :read :global "b" (v_int 7))
                                   (graph-node 3 :write :global "c" (v_int 7))))
              (acl2::set-equiv g.edges '((0 :asldata 1) (1 :aslpo 2) (1 :aslpo 3) (2 :asldata 3)))
              (equal g.outputs '(3)))
         orac))))

(local (define run-graph-test-global-initializers ()
         (with-local-stobj orac
           (mv-let (ok orac) (graph-test-global-initializers orac) ok))))
(assert-event (run-graph-test-global-initializers))

(local
 (define graph-test-collection (orac)
   (b* ((pos *dummy-position*)
        (env (graph-test-env :dev))
        (record (v_record (list (cons "hi" (v_bitvector 2 0)) (cons "lo" (v_bitvector 1 0)))))
        (env (declare_global env "bank" record))
        (value (v_bitvector 3 5))
        (env (declare_global env "payload" value))
        (target (lexpr (le_setcollectionfields "bank" '("hi" "lo")
                                               (list (intpair 1 2) (intpair 0 1))) pos))
        (stmt (stmt (s_assign target (expr (e_var "payload") pos)) pos))
        ((mv sequential orac) (eval_stmt env stmt :clk 12))
        (context (initial-graph-context))
        ((mv result orac context) (eval_stmt-graph env stmt :clk 12))
        ((execution-fragment writes) (graph-context->fragment context))
        ((unless (eval_result-case result :ev_normal)) (mv nil orac))
        ((unless (control_flow_state-case (ev_normal->res result) :continuing)) (mv nil orac))
        (env (continuing->env (ev_normal->res result)))
        (context (change-graph-context context :fragment (make-execution-fragment)))
        ((mv read orac context)
         (eval_expr-graph env (expr (e_getcollectionfields "bank" '("lo" "hi")) pos) :clk 12))
        ((execution-fragment reads) (graph-context->fragment context)))
     (mv (and (equal sequential result)
              (equal writes.nodes (list (graph-node 0 :read :global "payload" value)
                                        (graph-node 1 :write :global "bank.hi" (v_bitvector 2 2))
                                        (graph-node 2 :write :global "bank.lo" (v_bitvector 1 1))))
              (equal writes.edges '((0 :asldata 1) (0 :asldata 2)))
              (equal writes.outputs '(1 2))
              (eval_result-case read :ev_normal)
              (equal (expr_result->val (ev_normal->res read)) (v_bitvector 3 6))
              (equal reads.nodes (list (graph-node 3 :read :global "bank.lo" (v_bitvector 1 1))
                                       (graph-node 4 :read :global "bank.hi" (v_bitvector 2 2))))
              (not reads.edges)
              (equal reads.outputs '(3 4)))
         orac))))

(local (define run-graph-test-collection ()
         (with-local-stobj orac
           (mv-let (ok orac) (graph-test-collection orac) ok))))
(assert-event (run-graph-test-collection))
