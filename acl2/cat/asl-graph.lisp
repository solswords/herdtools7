(in-package "CAT")

(include-book "eval-ins")
(include-book "../asl/concurrent-interp")

;; One completed ASL execution. Event IDs are allocation order, even when
;; composition has rearranged the node list. They are NOT the CAT order.
(define asl-same-location ((a asl::graph-node-p) (b asl::graph-node-p))
  (and (equal (asl::graph-node->scope a) (asl::graph-node->scope b))
       (equal (asl::graph-node->identifier a) (asl::graph-node->identifier b))))

(define asl-location-index ((node asl::graph-node-p) (nodes asl::graph-nodes-p))
  :returns (index natp :rule-classes :type-prescription)
  (if (or (atom nodes) (asl-same-location node (car nodes)))
      0
    (1+ (asl-location-index node (cdr nodes)))))

(define asl-read-source ((node asl::graph-node-p) (nodes asl::graph-nodes-p)
                         (missing natp))
  :returns (id natp :rule-classes :type-prescription)
  (b* (((when (atom nodes)) (nfix missing))
       ((asl::graph-node w) (car nodes))
       (prev (asl-read-source node (cdr nodes) missing)))
    (if (and (eq w.direction :write)
             (asl-same-location node (car nodes))
             (< w.id (asl::graph-node->id node))
             (or (equal prev missing) (< prev w.id)))
        w.id prev)))

(define asl-events ((nodes asl::graph-nodes-p) (all asl::graph-nodes-p) (missing natp))
  :returns (events evtlist-p)
  :short "Use the ASL ID as the CAT UID. Recover typed values from the original
fragment by UID. The model only observes location equality and access kind."
  (b* (((when (atom nodes)) nil)
       (node (car nodes))
       ((asl::graph-node n) node)
       (addr (asl-location-index node all))
       (data (case n.direction
               (:branch (evt-b))
               (:write (evt-w addr 0 nil))
               (otherwise (evt-r addr 0 (if (eq n.scope :memory)
                                           missing
                                         (asl-read-source node all missing)))))))
    (cons (evt n.id 0 0 data) (asl-events (cdr nodes) all missing))))

(define asl-event-by-id ((id natp) (events evtlist-p))
  :returns (event (iff (evt-p event) event))
  (cond ((atom events) nil)
        ((equal (evt->uid (car events)) id) (evt-fix (car events)))
        (t (asl-event-by-id id (cdr events)))))

(define asl-relation ((edges asl::graph-edges-p) label (events evtlist-p))
  :returns (rel relation-p)
  :short "A nil label selects all generators of partial_po."
  (b* (((when (atom edges)) nil)
       ((asl::graph-edge edge) (car edges))
       (rest (asl-relation (cdr edges) label events))
       ((when (and label (not (eq label edge.label)))) rest)
       (src (asl-event-by-id edge.source events))
       (dst (asl-event-by-id edge.target events)))
    (if (and src dst) (insert (evtpair src dst) rest) rest)))

;; Mirror reg_of_scope_id in herd/ASLSem.ml. Other global names are
;; ASL storage too, and must disappear from the architectural projection.
(define asl-member-p (kind (node asl::graph-node-p) (ports acl2::nat-listp))
  (b* (((asl::graph-node n) node)
       (memory (eq n.scope :memory))
       (reg (and (not memory) (not (eq n.direction :branch))))
       (readp (eq n.direction :read)))
    (case kind
      (:local (and reg (not (and (eq n.scope :global)
                                 (member-equal n.identifier
                                   '("RESADDR" "_SP_EL0" "PSTATE.N" "PSTATE.Z"
                                     "PSTATE.C" "PSTATE.V" "_PC"))))))
      (:wpc (and (eq n.scope :global) (equal n.identifier "_PC") (eq n.direction :write)))
      (:addr (member n.id ports))
      (:rreg (and reg readp))
      (:wreg (and reg (not readp)))
      (:r (and memory readp))
      (:w (and memory (not readp)))
      (:m memory))))

(define asl-select (kind (nodes asl::graph-nodes-p) (ports acl2::nat-listp) (events evtlist-p))
  :returns (selected evtlist-p)
  (b* (((when (or (atom nodes) (atom events))) nil)
       (rest (asl-select kind (cdr nodes) ports (cdr events))))
    (if (asl-member-p kind (car nodes) ports)
        (cons (evt-fix (car events)) rest) rest)))

(define asl-inputs ((context asl::graph-context-p))
  :returns (mv (ex execgraph-p) (env env-p))
  (b* (((asl::graph-context c) context)
       ((asl::execution-fragment g) c.fragment)
       (events (asl-events g.nodes g.nodes c.next-id))
       (ports c.address-ports)
       (env (env-update "ASLLocal" (v_set (asl-select :local g.nodes ports events)) nil))
       (env (env-update "ADDR" (v_set (asl-select :addr g.nodes ports events)) env))
       (env (env-update "WPC" (v_set (asl-select :wpc g.nodes ports events)) env))
       (env (env-update "Rreg" (v_set (asl-select :rreg g.nodes ports events)) env))
       (env (env-update "Wreg" (v_set (asl-select :wreg g.nodes ports events)) env))
       (env (env-update "M" (v_set (asl-select :m g.nodes ports events)) env))
       (env (env-update "R" (v_set (asl-select :r g.nodes ports events)) env))
       (env (env-update "W" (v_set (asl-select :w g.nodes ports events)) env))
       (env (env-update "rf-reg" (v_rel (rf-relation events)) env))
       ;; Oracle reads have no memory write witness in an ASL execution.
       (env (env-update "rf" (v_rel nil) env))
       (env (env-update "partial_po" (v_rel (asl-relation g.edges nil events)) env))
       (env (env-update "iico_data" (v_rel (asl-relation g.edges :asldata events)) env))
       (env (env-update "iico_ctrl" (v_rel (asl-relation g.edges :aslctrl events)) env)))
    (mv (execgraph events) env)))

(define run-asl-cat ((model inslist-p) (context asl::graph-context-p))
  :returns (mv err (results resultlist-p))
  (b* (((mv ex env) (asl-inputs context)))
    (eval-inslist model :ex ex :result (make-result :judgement :allowed :env env)
                  :reclimit 100)))
