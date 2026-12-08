(in-package "ASL")

(include-book "concurrent-interp")

;; F declares x from a global a, then assigns x back to a.
(local
 (defun graph-test-env (revision)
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
 (defun graph-test-calls (revision orac)
   (declare (xargs :stobjs orac :verify-guards nil))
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
 (defun run-graph-test-calls (revision)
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
 (defun graph-test-memory-call (orac)
   (declare (xargs :stobjs orac :verify-guards nil))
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

(local (defun run-graph-test-memory-call ()
         (with-local-stobj orac
           (mv-let (ok orac) (graph-test-memory-call orac) ok))))
(assert-event (run-graph-test-memory-call))

;; The guard for a conditional expression must not capture the left operand
;; of an enclosing binary expression. A literal branch has no output nodes.
(local
 (defun graph-test-conditional (orac)
   (declare (xargs :stobjs orac :verify-guards nil))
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
(local (defun run-graph-test-conditional ()
         (with-local-stobj orac
           (mv-let (ok orac) (graph-test-conditional orac) ok))))
(assert-event (run-graph-test-conditional))
