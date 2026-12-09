(in-package "ASL")
(include-book "../concurrent-interp")
(include-book "../toplevel")

;; Emit tuple-valued storage and slots as JSON. Bitvectors carry their width.
(defines unit-print-tuple-value
  (define unit-print-tuple-value ((x val-p))
    :measure (val-count x)
    (val-case x
      :v_int (cw "~x0" x.val)
      :v_bool (cw "~s0" (if x.val "true" "false"))
      :v_bitvector (cw "{\"bits\":[~x0,~x1]}" x.len x.val)
      :v_record (progn$ (cw "{\"fields\":[") (unit-print-tuple-fields x.rec) (cw "]}"))
      :v_array (progn$ (cw "[") (unit-print-tuple-items x.arr) (cw "]"))
      :otherwise (cw "UNSUPPORTED")))
  (define unit-print-tuple-fields ((x val-imap-p))
    :measure (val-imap-count x)
    :hints ('(:expand ((val-imap-count x))))
    (b* (((when (omap::emptyp (val-imap-fix x))) nil)
         ((mv name val) (omap::head x)))
      (progn$ (cw "[\"~s0\"," name)
              (unit-print-tuple-value val)
              (cw "]")
              (and (not (omap::emptyp (omap::tail x))) (cw ","))
              (unit-print-tuple-fields (omap::tail x)))))
  (define unit-print-tuple-items ((x vallist-p))
    :measure (vallist-count x)
    (if (atom x) nil
      (progn$ (unit-print-tuple-value (car x))
              (and (consp (cdr x)) (cw ","))
              (unit-print-tuple-items (cdr x))))))

(define unit-print-throw-fields ((fields val-imap-p))
  :measure (acl2-count fields)
  (b* (((when (omap::emptyp fields)) nil)
       ((mv name value) (omap::head fields))
       (- (val-case value
            :v_int (cw "FIELD ~s0 int ~x1~%" name value.val)
            :v_bool (cw "FIELD ~s0 bool ~s1~%" name (if value.val "TRUE" "FALSE"))
            :v_bitvector (cw "FIELD ~s0 bits ~x1 ~x2~%" name value.len value.val)
            :v_record (progn$ (cw "FIELD ~s0 aggregate " name)
                              (unit-print-tuple-value value) (cw "~%"))
            :v_array (progn$ (cw "FIELD ~s0 aggregate " name)
                             (unit-print-tuple-value value) (cw "~%"))
            :otherwise (cw "UNSUPPORTED-FIELD ~s0~%" name))))
    (unit-print-throw-fields (omap::tail fields))))

;; Emit records for the deterministic scalar fragment covered by this suite.
;; Unsupported action shapes are a harness error, never an omitted event.
(define unit-print-node ((node graph-node-p))
  (b* (((graph-node n) node)
       ((when (eq n.direction :branch)) (cw "ASL-BRANCH ~x0~%" n.id))
       (dir (if (eq n.direction :read) "R" "W"))
       ((when (and (eq n.scope :memory) (natp n.identifier)
                   (val-case n.value :v_bitvector)))
        (cw "ASL-MEMORY ~x0 ~s1 ~x2 ~x3 ~x4~%" n.id dir n.identifier
            (v_bitvector->len n.value) (v_bitvector->val n.value)))
       ((when (and (eq n.scope :exception) (natp n.identifier) (val-case n.value :v_record)))
        (progn$ (cw "ASL-EXCEPTION ~x0 ~s1 ~x2~%" n.id dir n.identifier)
                (unit-print-throw-fields (v_record->rec n.value))
                (cw "END-RECORD~%")))
       (globalp (eq n.scope :global))
       ((unless (and (or globalp (graph-call-scope-p n.scope)) (stringp n.identifier)))
        (cw "ASL-UNSUPPORTED ~x0~%" node))
       (fn (if globalp "@global" (graph-call-scope->function n.scope)))
       (frame (if globalp 0 (graph-call-scope->id n.scope))))
    (val-case n.value
      :v_record (progn$ (cw "ASL-RECORD ~x0 ~s1 ~s2 ~x3 ~s4~%" n.id dir fn frame n.identifier)
                        (unit-print-throw-fields n.value.rec)
                        (cw "END-RECORD~%"))
      :v_array (progn$ (cw "ASL-TUPLE ~x0 ~s1 ~s2 ~x3 ~s4 " n.id dir fn frame n.identifier)
                       (unit-print-tuple-value n.value)
                       (cw "~%"))
      :v_bitvector (cw "ASL-BITS ~x0 ~s1 ~s2 ~x3 ~s4 ~x5 ~x6~%"
                       n.id dir fn frame n.identifier n.value.len n.value.val)
      :v_bool (cw "ASL-BOOL ~x0 ~s1 ~s2 ~x3 ~s4 ~s5~%"
                  n.id dir fn frame n.identifier (if n.value.val "TRUE" "FALSE"))
      :v_int (cw "ASL-NODE ~x0 ~s1 ~s2 ~x3 ~s4 ~x5~%"
                 n.id dir fn frame n.identifier n.value.val)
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

(define unit-print-outcome ((result eval_result-p))
  (eval_result-case result
    :ev_normal (cw "OUTCOME normal~%")
    :ev_error (cw "OUTCOME error ~s0~%" result.desc)
    :ev_throwing
    (b* (((unless result.throwdata) (cw "UNSUPPORTED implicit throw~%"))
         ((throwdata thrown) result.throwdata)
         (- (cw "OUTCOME throw ~s0~%" thrown.ty)))
      (val-case thrown.val
        :v_record (unit-print-throw-fields thrown.val.rec)
        :otherwise (cw "UNSUPPORTED exception value~%")))))

(define unit-print-address-ports ((nodes graph-nodes-p) (ports acl2::nat-listp))
  (b* (((when (atom nodes)) nil)
       (id (graph-node->id (car nodes)))
       (- (and (member id ports) (cw "ASL-ADDR-PORT ~x0~%" id))))
    (unit-print-address-ports (cdr nodes) ports)))

(define unit-run ((tenv static_env_global-p) (ast ast-p) (reads true-listp) orac)
  (b* (((mv result orac context) (eval_main-graph tenv ast (initial-graph-context reads)))
       ((when (eval_result-case result :ev_error))
        (mv result orac))
       ((when (graph-context->memory-reads context))
        (mv (ev_error "Unused external reads" reads nil) orac))
       (frag (graph-context->fragment context))
       (- (cw "UNIT-GRAPH~%"))
       (- (unit-print-address-ports (execution-fragment->nodes frag) (graph-context->address-ports context)))
       (- (unit-print-nodes (execution-fragment->nodes frag)))
       (- (unit-print-edges (execution-fragment->edges frag))))
    (mv result orac)))
