;;****************************************************************************;;
;;                                ASLRef                                      ;;
;;****************************************************************************;;
;;
;; SPDX-FileCopyrightText: Copyright 2025 Arm Limited and/or its affiliates <open-source-office@arm.com>
;; SPDX-License-Identifier: BSD-3-Clause
;;
;;****************************************************************************;;
;; Disclaimer:                                                                ;;
;; This material covers both ASLv0 (viz, the existing ASL pseudocode language ;;
;; which appears in the Arm Architecture Reference Manual) and ASLv1, a new,  ;;
;; experimental, and as yet unreleased version of ASL.                        ;;
;; This material is work in progress, more precisely at pre-Alpha quality as  ;;
;; per Arm’s quality standards.                                               ;;
;; In particular, this means that it would be premature to base any           ;;
;; production tool development on this material.                              ;;
;; However, any feedback, question, query and feature request would be most   ;;
;; welcome; those can be sent to Arm’s Architecture Formal Team Lead          ;;
;; Jade Alglave <jade.alglave@arm.com>, or by raising issues or PRs to the    ;;
;; herdtools7 github repository.                                              ;;
;;****************************************************************************;;

(in-package "ASL")

(include-book "../../proof-utils")
(include-book "std/util/defconsts" :dir :System)

(defmacro define-stdlib-environment (static-env ast file revision)
  (let ((env-const (acl2::packn-pos (list '* static-env '*) static-env))
        (ast-const (acl2::packn-pos (list '* ast '*) ast)))
    `(progn
       (defconsts (,env-const ,ast-const state)
         (b* (((mv err static-env ast state) (read-ast-file ,file)))
           (and err (er hard? ',static-env "~@0" err))
           (mv static-env ast state)))
       (assert-event (eq (static_env_global->asl1_revision ,env-const) ,revision))
       (define ,static-env ()
         :returns (static-env static_env_global-p)
         ,env-const
         ///
         (in-theory (disable (,static-env))))
       (define ,ast ()
         :returns (ast ast-p)
         ,ast-const
         ///
         (in-theory (disable (,ast)))))))

; (depends-on "stdlib-eac2-ast.lsp")
; (depends-on "stdlib-eac2-prim-ast.lsp")
; (depends-on "stdlib-dev-ast.lsp")
; (depends-on "stdlib-dev-prim-ast.lsp")
(define-stdlib-environment stdlib-static-env stdlib-ast
  "stdlib-eac2-ast.lsp" :eac2)
(define-stdlib-environment stdlib-prim-static-env stdlib-prim-ast
  "stdlib-eac2-prim-ast.lsp" :eac2)
(define-stdlib-environment stdlib-static-env-dev stdlib-ast-dev
  "stdlib-dev-ast.lsp" :dev)
(define-stdlib-environment stdlib-prim-static-env-dev stdlib-prim-ast-dev
  "stdlib-dev-prim-ast.lsp" :dev)

;; Each variant supplies an environment function, a dependency table, and a
;; theorem suffix. Earlier variants can supply proofs for later variants.
(defconst *stdlib-proof-variants*
  '((stdlib-static-env asl-subprogram-table "")
    (stdlib-prim-static-env asl-prim-subprogram-table "-PRIM")
    (stdlib-static-env-dev asl-subprogram-table-dev "-DEV")
    (stdlib-prim-static-env-dev asl-prim-subprogram-table-dev "-PRIM-DEV")))

(defun stdlib-proof-environment (env-fn state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((er (cons & env))
        (acl2::simple-translate-and-eval
         (list env-fn) nil nil (msg "static env ~x0" env-fn)
         'def-asl-subprogram-stdlib (w state) state t)))
    (value env)))

(defun stdlib-reusable-proof (variants function dependencies env state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((when (endp variants)) (value nil))
       ((list env-fn table &) (car variants))
       (entry (cdr (assoc-equal function (table-alist table (w state)))))
       ((list prior-dependencies & & theorem) entry)
       ((unless (and theorem (subsetp-equal prior-dependencies dependencies)))
        (stdlib-reusable-proof (cdr variants) function dependencies env state))
       ((er prior-env) (stdlib-proof-environment env-fn state))
       ((when (and (eq (version-eac2-or-before env)
                       (version-eac2-or-before prior-env))
                   (subprograms-match prior-dependencies env prior-env)))
        (value theorem)))
    (stdlib-reusable-proof (cdr variants) function dependencies env state)))

(defun stdlib-prior-proof-names (name variants)
  (declare (xargs :mode :program))
  (if (endp variants)
      nil
    (cons (acl2::packn-pos (list name (caddar variants)) name)
          (stdlib-prior-proof-names name (cdr variants)))))

(defun def-asl-subprogram-stdlib-variant (name args variant prior state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((list env-fn table suffix) variant)
       (prior-names (stdlib-prior-proof-names name prior))
       (name (acl2::packn-pos (list name suffix) name))
       ((er env) (stdlib-proof-environment env-fn state))
       (function (cadr (assoc-keyword :function args)))
       (fn-struct (cdr (hons-assoc-equal function (static_env_global->subprograms env))))
       ((func-ses fn-struct))
       ((func f) fn-struct.fn)
       (direct (collect-direct-subprograms f.body nil))
       (dependencies (cons function
                           (collect-transitive-subprograms direct (table-alist table (w state)) nil)))
       ((er theorem) (stdlib-reusable-proof prior function dependencies env state))
       (args (if theorem
                 (list* :no-expand-hint t
                        :hints `(("Goal" :in-theory (enable ,theorem
                                                           ,(acl2::packn-pos (list theorem '-terminates) theorem))))
                        (acl2::remove-keyword :hints
                         (acl2::remove-keyword :no-expand-hint
                          (acl2::remove-keyword :enable
                           (acl2::remove-keyword :disable args)))))
               args))
       ((er events) (def-asl-subprogram-fn name (list* :static-env (list env-fn)
                                                       :table-name table args)
                                          state)))
    ;; Enable only the selected earlier correctness theorem. Equivalent
    ;; rules can rewrite each other's hypotheses and hidden results.
    (value `(encapsulate nil
              (local (in-theory (disable ,@prior-names)))
              ,events))))

(defun stdlib-variant-proof-events (name args variants prior)
  (declare (xargs :mode :program))
  (if (endp variants)
      nil
    (cons `(make-event (def-asl-subprogram-stdlib-variant
                         ',name ',args ',(car variants) ',(reverse prior) state))
          (stdlib-variant-proof-events name args (cdr variants)
                                      (cons (car variants) prior)))))

(defmacro def-asl-subprogram-stdlib (name &rest args)
  `(defsection ,name
     ,@(cadr (assoc-keyword :prepwork args))
     ,@(stdlib-variant-proof-events name args *stdlib-proof-variants* nil)))

(defmacro defloop-stdlib (name &rest args)
  `(progn
     (defloop ,name ,@args)
     (defloop ,(acl2::packn-pos (list name '-dev) name)
       :static-env (stdlib-static-env-dev)
       ,@(subst 'stdlib-static-env-dev 'stdlib-static-env args))))
