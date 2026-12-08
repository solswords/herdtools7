(in-package "ASL")
(include-book "../concurrent-interp")
(include-book "../toplevel")

;; Emit records for the deterministic scalar fragment covered by this suite.
;; Unsupported action shapes are a harness error, never an omitted event.
(define unit-print-node ((node graph-node-p))
  (b* (((graph-node n) node)
       (dir (if (eq n.direction :read) "R" "W"))
       ((when (and (eq n.scope :memory) (natp n.identifier)
                   (val-case n.value :v_bitvector)))
        (cw "ASL-MEMORY ~x0 ~s1 ~x2 ~x3 ~x4~%" n.id dir n.identifier
            (v_bitvector->len n.value) (v_bitvector->val n.value)))
       ((unless (and (graph-call-scope-p n.scope) (stringp n.identifier)))
        (cw "ASL-UNSUPPORTED ~x0~%" node))
       ((graph-call-scope scope) n.scope))
    (val-case n.value
      :v_bitvector (cw "ASL-BITS ~x0 ~s1 ~s2 ~x3 ~s4 ~x5 ~x6~%"
                       n.id dir scope.function scope.id n.identifier n.value.len n.value.val)
      :v_int (cw "ASL-NODE ~x0 ~s1 ~s2 ~x3 ~s4 ~x5~%"
                 n.id dir scope.function scope.id n.identifier n.value.val)
      :otherwise (cw "ASL-UNSUPPORTED ~x0~%" node))))

(define unit-print-nodes ((nodes graph-nodes-p))
  (if (endp nodes) nil
    (prog2$ (unit-print-node (car nodes))
            (unit-print-nodes (cdr nodes)))))

(define unit-print-edges ((edges graph-edges-p))
  (b* (((when (endp edges)) nil)
       ((graph-edge edge) (car edges))
       (- (cw "ASL-EDGE ~x0 ~x1 ~x2~%" edge.source edge.label edge.target)))
    (unit-print-edges (cdr edges))))

(define unit-run ((tenv static_env_global-p) (ast ast-p) (reads true-listp) orac)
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
