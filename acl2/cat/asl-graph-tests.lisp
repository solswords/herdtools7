(in-package "CAT")

(include-book "asl-model")

;; _SP_EL0 -> tmp -> _PC. Only the register endpoints should survive.
(local
 (define test-asl-projection (asl::orac)
   (b* ((pos asl::*dummy-position*)
        (decl (asl::stmt (asl::s_decl :ldk_var (asl::ldi_var "tmp") nil
                                      (asl::expr (asl::e_var "_SP_EL0") pos)) pos))
        (write (asl::stmt (asl::s_assign (asl::lexpr (asl::le_var "_PC") pos)
                                         (asl::expr (asl::e_var "tmp") pos)) pos))
        (env (asl::make-env :global (asl::make-global-env :static (asl::make-static_env_global :asl1_revision :dev))
                            :local (asl::empty-local-env)))
        (env (asl::declare_global env "_PC" (asl::v_int 0)))
        (env (asl::declare_global env "_SP_EL0" (asl::v_int 7)))
        ((mv res asl::orac ctx)
         (asl::eval_stmt-graph env (asl::stmt (asl::s_seq decl write) pos)
                               :clk 10 :context (asl::initial-graph-context) :orac asl::orac))
        ((mv err results) (eval-asl-model ctx))
        ((unless (consp results)) (mv nil asl::orac))
        (out (result->env (car results)))
        ((mv ex &) (asl-inputs ctx))
        (events (execgraph->evts ex))
        (src (asl-event-by-id 0 events))
        (dst (asl-event-by-id 3 events)))
     (mv (and src dst (asl::eval_result-case res :ev_normal)
              (not err) (equal (len results) 1)
              (eq (result->judgement (car results)) :allowed)
              (equal (env-lookup "AArch64" out) (v_set (list src dst)))
              (equal (env-lookup "AArch64_Finals" out) (v_set (list dst)))
              (equal (env-lookup "aarch64_iico_data" out)
                     (v_rel (insert (evtpair src dst) nil))))
         asl::orac))))

(local (define check-asl-projection ()
         (with-local-stobj asl::orac
           (mv-let (ok asl::orac) (test-asl-projection asl::orac) ok))))
(assert-event (check-asl-projection))

;; A named acyclicity check is mandatory.
(assert-event
 (b* ((ctx (asl::graph-access :read :global "_PC" (asl::v_int 0)
                               (asl::initial-graph-context)))
      (frag (asl::graph-context->fragment ctx))
      (bad (asl::change-execution-fragment frag :edges (list (asl::graph-edge 0 :aslpo 0))))
      ((mv err results) (eval-asl-model (asl::graph-set-fragment ctx bad))))
   (and (not err) (consp results) (eq (result->judgement (car results)) :forbidden))))

;; Address flow through a local temporary to a load. A subsequent same-address
;; store consumes a different architectural register as its payload.
(assert-event
 (b* ((v (asl::v_bitvector 64 8))
      (nodes (list (asl::graph-node 0 :read :global "_SP_EL0" v)
                   (asl::graph-node 1 :write :entry "addr" v)
                   (asl::graph-node 2 :read :entry "addr" v)
                   (asl::graph-node 3 :read :memory 8 v)
                   (asl::graph-node 4 :read :global "_PC" v)
                   (asl::graph-node 5 :write :memory 8 v)))
      (edges '((0 :asldata 1) (1 :aslpo 2) (2 :asldata 3)
               (3 :aslpo 4) (4 :asldata 5)))
      (ctx (asl::make-graph-context
            :next-id 6 :address-ports '(2)
            :fragment (asl::make-execution-fragment :nodes nodes :edges edges)))
      ((mv err results) (eval-asl-model ctx))
      (out (result->env (car results)))
      ((mv ex &) (asl-inputs ctx))
      (events (execgraph->evts ex)))
   (and (not err) (eq (result->judgement (car results)) :allowed)
        (equal (env-lookup "AArch64_ADDR" out) (v_set (list (nth 0 events))))
        (equal (env-lookup "AArch64_DATA" out) (v_set (list (nth 4 events))))
        (equal (env-lookup "aarch64_iico_order" out)
               (v_rel (list (evtpair (nth 3 events) (nth 5 events))))))))

;; A branch controlled by a register read and controlling a PC write is
;; significant in the final projection.
(assert-event
 (b* ((nodes (list (asl::graph-node 0 :read :global "PSTATE.Z" (asl::v_bool t))
                   (asl::graph-node 1 :branch :entry "test" (asl::v_bool t))
                   (asl::graph-node 2 :write :global "_PC" (asl::v_int 8))))
      (ctx (asl::make-graph-context
            :next-id 3 :fragment (asl::make-execution-fragment
                                  :nodes nodes :edges '((0 :asldata 1) (1 :aslctrl 2)))))
      ((mv err results) (eval-asl-model ctx))
      (out (result->env (car results)))
      ((mv ex &) (asl-inputs ctx))
      (events (execgraph->evts ex)))
   (and (not err) (eq (result->judgement (car results)) :allowed)
        (equal (env-lookup "AArch64_BCC" out) (v_set (list (nth 1 events))))
        (member-equal (nth 1 events) (v_set->evts (env-lookup "AArch64" out)))
        (equal (env-lookup "aarch64_iico_ctrl" out)
               (v_rel (list (evtpair (nth 1 events) (nth 2 events))))))))
