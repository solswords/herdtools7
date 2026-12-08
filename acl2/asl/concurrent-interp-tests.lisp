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
        (context (initial-graph-context nil))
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
 (b* ((context (initial-graph-context '(42)))
      (addr (v_bitvector 64 128))
      (width (list (v_int 8)))
      ((mv read context) (graph-memory-access "read_memory" width (list addr) (graph-test-env :dev) context))
      ((mv write context) (graph-memory-access "write_memory" width (list addr (v_bitvector 8 7))
                                               (graph-test-env :dev) context))
      ((mv missing &) (graph-memory-access "read_memory" width (list addr) (graph-test-env :dev) context)))
   (and (eval_result-case read :ev_normal)
        (equal (func_result->vals (ev_normal->res read)) (list (v_bitvector 8 42)))
        (eval_result-case write :ev_normal)
        (eval_result-case missing :ev_error)
        (equal (graph-context->next-id context) 2))))

;; A subprogram carrying Herd's raw-read signature dispatches through the
;; generated evaluator, including when its ASL fallback body is present.
(local
 (define graph-test-memory-call (orac)
   (b* ((ty (ty (t_bool) *dummy-position*))
        (fn (make-func :name "read_memory" :subprogram_type :st_function
                       :parameters (list (maybe-typed_identifier "N" ty))
                       :args (list (typed_identifier "addr" ty))
                       :body (sb_asl (stmt (s_pass) *dummy-position*))))
        (static (make-static_env_global
                 :asl1_revision :dev
                 :subprograms (list (cons "read_memory" (make-func-ses :fn fn)))))
        (env (make-env :global (make-global-env :static static) :local (empty-local-env)))
        (context (initial-graph-context '(42 19)))
        ((mv result orac context)
         (eval_subprogram-graph env "read_memory" (list (v_int 8)) (list (v_bitvector 64 128))
                                :clk 4))
        (val (v_bitvector 8 42)))
     (mv (and (eval_result-case result :ev_normal)
              (equal (func_result->vals (ev_normal->res result)) (list val))
              (equal (graph-context->memory-reads context) '(19))
              (equal (execution-fragment->nodes (graph-context->fragment context))
                     (list (list 1 :read :memory 128 val))))
         orac))))

(local (define run-graph-test-memory-call ()
         (with-local-stobj orac
           (mv-let (ok orac) (graph-test-memory-call orac) ok))))
(assert-event (run-graph-test-memory-call))

;; The guard for a conditional expression must not capture the left operand
;; of an enclosing binary expression. A literal branch has no output nodes.
(local
 (define graph-test-conditional (orac)
   (b* ((pos *dummy-position*)
        (env (declare_local_identifier (graph-test-env :dev) "b" (v_bool t)))
        (a (expr (e_var "a") pos))
        (b-expr (expr (e_var "b") pos))
        (literal (expr (e_literal (l_int 1)) pos))
        (choice (expr (e_cond b-expr literal a) pos))
        (sum (expr (e_binop :add a choice) pos))
        (context (initial-graph-context nil))
        ((mv res orac context) (eval_expr-graph env sum :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case res :ev_normal)
              (equal (expr_result->val (ev_normal->res res)) (v_int 8))
              (equal (len g.nodes) 2)
              (not g.edges)
              (equal g.outputs '(0)))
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
        (context (initial-graph-context nil))
        ((mv direct orac produced) (eval_subprogram-graph env "pair" nil nil :clk 5))
        ((mv res orac context) (eval_stmt-graph env assign :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (equal direct seq)
              (eval_result-case seq :ev_normal)
              (equal (func_result->vals (ev_normal->res seq))
                     (list (v_array (list (v_int 2) (v_int 5)))))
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
        (context (initial-graph-context nil))
        ((mv res orac context) (eval_expr-graph env choice :clk 5))
        ((execution-fragment g) (graph-context->fragment context)))
     (mv (and (eval_result-case res :ev_normal)
              (equal (expr_result->val (ev_normal->res res)) (v_int 7))
              (equal g.nodes (list (list 0 :read :entry "guard" (v_bool take-then))
                                   (list 1 :read :entry (if take-then "left" "right") (v_int 7))))
              (equal g.edges '((0 :aslctrl 1)))
              (equal g.outputs '(1)))
         orac))))

(local
 (define run-graph-test-selected-arm ((take-then booleanp))
   (with-local-stobj orac
     (mv-let (ok orac) (graph-test-selected-arm take-then orac) ok))))

(assert-event (run-graph-test-selected-arm t))
(assert-event (run-graph-test-selected-arm nil))
