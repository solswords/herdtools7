(in-package "ASL")
(include-book "../../cat/asl-model")

(defun unit-cat-events (events)
  (declare (xargs :mode :program))
  (and (consp events)
    (prog2$ (cw " ~x0" (cat::evt->uid (car events)))
            (unit-cat-events (cdr events)))))

(defun unit-cat-pairs (pairs)
  (declare (xargs :mode :program))
  (and (consp pairs)
    (prog2$ (cw " ~x0 ~x1" (cat::evt->uid (cat::evtpair->from (car pairs)))
                (cat::evt->uid (cat::evtpair->to (car pairs))))
            (unit-cat-pairs (cdr pairs)))))

(defun unit-cat-bindings (names env)
  (declare (xargs :mode :program))
  (and (consp names)
    (b* ((name (car names))
         (v (cat::env-lookup name env))
         (- (cat::val-case v
              :v_set (prog2$ (cw "SET ~s0" name) (unit-cat-events v.evts))
              :v_rel (prog2$ (cw "REL ~s0" name) (unit-cat-pairs v.rel))
              :otherwise (cw "UNSUPPORTED ~s0" name)))
         (- (cw "~%")))
      (unit-cat-bindings (cdr names) env))))

(defun unit-cat (context)
  (declare (xargs :mode :program))
  (b* (((mv err results) (cat::eval-asl-model context))
       ((when (or err (not (equal (len results) 1)))) (cw "CAT error ~x0~%" err))
       (result (car results))
       ((when (eq (cat::result->judgement result) :forbidden)) (cw "CAT forbidden~%"))
       (- (cw "CAT allowed~%")))
    (unit-cat-bindings '("AArch64" "AArch64_Finals" "AArch64_ADDR" "AArch64_DATA"
                         "AArch64_BCC" "aarch64_iico_data" "aarch64_iico_ctrl"
                         "aarch64_iico_order")
                       (cat::result->env result))))
