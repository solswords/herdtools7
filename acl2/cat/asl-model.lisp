(in-package "CAT")

(include-book "asl-graph")
(include-book "std/util/defconsts" :dir :system)

; (depends-on "asl.cat.lsp")
(acl2::defconsts (& *asl-model* state)
  (read-ast-file "asl.cat.lsp"))

(assert-event (and (consp *asl-model*) (inslist-p *asl-model*)))

(define eval-asl-model ((context asl::graph-context-p))
  :short "Run herd/libdir/asl.cat on a completed ASL graph context."
  :returns (mv err (results resultlist-p))
  (run-asl-cat *asl-model* context))
