;; Loaded by run.py in the saved acl2asl image, after reading the typed AST.
(in-package "ASL")

(set-fmt-hard-right-margin 1000000 state)
(set-fmt-soft-right-margin 1000000 state)

(b* ((token (@ :compliance-token))
     (- (cw "~%~s0 BEGIN~%" token))
     (orac (acl2::update-oracle-mode 1 orac))
     ((mv result orac) (run (@ :static-env) (@ :ast)))
     ;; This added newline belongs to the protocol, not the ASL output.
     (- (cw "~%~s0 END~%" token))
     (- (eval_result-case result
          :ev_normal (cw "~s0 RESULT SUCCESS~%" token)
          :ev_error (prog2$ (cw "~s0 RESULT ERROR ~s1~%" token result.desc)
                            (cw "Error data: ~x0~%Backtrace: ~x1~%"
                                result.data result.backtrace))
          :ev_throwing (prog2$ (cw "~s0 RESULT ERROR DE_UE: Uncaught exception~%" token)
                               (cw "Exception: ~x0~%" result.throwdata)))))
  (mv nil orac state))

;; Interpreter failure is conveyed by RESULT; a nonzero process status instead
;; means that the harness/image failed. main's integer return is not an exit
;; status here: asllib/compliance/asltest.ml also ignores it.
(exit 0)
