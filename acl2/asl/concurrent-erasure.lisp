(in-package "ASL")

(include-book "concurrent-interp")
(local (include-book "clause-processors/just-expand" :dir :system))

(local (in-theory (acl2::disable* (tau-system) xor not eval_result-kind-possibilities
                                  (:rules-of-class :congruence :here))))
(defmacro erasure-expand (&rest patterns)
  `(let ((expand (acl2::just-expand-cp-parse-hints ',patterns world)))
     `(:computed-hint-replacement ((acl2::expand-marked))
       :clause-processor (acl2::mark-expands-cp clause '(t t ,expand))
       :do-not-induct t)))

;; Generate the same unconditional projection theorem for every evaluator.
;; Reading the shared template keeps the induction exhaustive as it evolves.
(local
 (defun erasure-theorems (names world)
   (declare (xargs :mode :program))
   (if (atom names) nil
     (b* ((name (car names))
          (graph (intern-in-package-of-symbol (concatenate 'string (symbol-name name) "-GRAPH") name))
          (formals (macro-args name world))
          (args (take (- (len formals) (len (member '&key formals))) formals)))
       (cons
        `(std::defret <fn>-erasure
           (and (equal res (mv-nth 0 (,name ,@args)))
                (equal new-orac (mv-nth 1 (,name ,@args))))
           :hints ((erasure-expand
                    (:free (,@args clk orac context) (,graph ,@args))
                    (:free (,@args clk orac) (,name ,@args))))
           :fn ,graph)
        (erasure-theorems (cdr names) world))))))

(make-event
 (b* ((defs (find-form-by-car 'defines *asl-graph-interpreter-template*))
      (names (acl2::strip-cadrs (keep-define-forms-in-list defs))))
   `(std::defret-mutual concurrent-erasure
      ,@(erasure-theorems names (w state))
      :mutual-recursion asl-interpreter-mutual-recursion-graph)))
