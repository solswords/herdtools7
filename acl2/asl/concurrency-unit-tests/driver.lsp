(in-package "ASL")
(include-book "../concurrent-interp")
(include-book "../toplevel")

;; Emit records for the deterministic scalar fragment covered by this suite.
;; Unsupported action shapes are a harness error, never an omitted event.
(defun unit-print-nodes (nodes)
  (if (endp nodes) nil
    (b* (((list id dir scope name value) (car nodes))
         (d (if (eq dir :read) "R" "W"))
         ((when (and (eq scope :memory) (natp name) (val-case value :v_bitvector)))
          (prog2$ (cw "ASL-MEMORY ~x0 ~s1 ~x2 ~x3 ~x4~%" id d name
                      (v_bitvector->len value) (v_bitvector->val value))
                  (unit-print-nodes (cdr nodes))))
         ((when (and (consp scope) (stringp name) (val-case value :v_bitvector)))
          (prog2$ (cw "ASL-BITS ~x0 ~s1 ~s2 ~x3 ~s4 ~x5 ~x6~%"
                      id d (car scope) (cadr scope) name
                      (v_bitvector->len value) (v_bitvector->val value))
                  (unit-print-nodes (cdr nodes))))
         ((unless (and (member-eq dir '(:read :write)) (consp scope)
                       (stringp name) (val-case value :v_int)))
          (cw "ASL-UNSUPPORTED ~x0~%" (car nodes)))
         (- (cw "ASL-NODE ~x0 ~s1 ~s2 ~x3 ~s4 ~x5~%"
                id d (car scope) (cadr scope) name (v_int->val value))))
      (unit-print-nodes (cdr nodes)))))

(defun unit-print-edges (edges)
  (if (endp edges) nil
    (prog2$ (cw "ASL-EDGE ~x0 ~x1 ~x2~%" (caar edges) (cadar edges) (caddar edges))
            (unit-print-edges (cdr edges)))))

(defun unit-run (tenv ast reads orac)
  (declare (xargs :stobjs orac :verify-guards nil))
  (b* ((env (make-env :local (empty-local-env) :global (make-global-env :static tenv)))
       ((mv (evo env) orac) (eval_globals env ast))
       ((evo main) (find_main tenv))
       (context (initial-graph-context reads))
       ((mv result orac context)
        (eval_subprogram-graph env main nil nil :clk *main-initial-clock*))
       ((unless (eval_result-case result :ev_normal))
        (mv result orac))
       ((when (graph-context->memory-reads context))
        (mv (ev_error "Unused external reads" reads nil) orac))
       (frag (graph-context->fragment context))
       (- (unit-print-nodes (execution-fragment->nodes frag)))
       (- (unit-print-edges (execution-fragment->edges frag))))
    (mv (ev_normal :unit-complete) orac)))
