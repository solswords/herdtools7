all : top.cert

ASLREF ?= aslref
CERT_PL ?= cert.pl
STDLIB_VERSIONS := eac2 dev
ASLREF_VERSION_eac2 := --version-eac2
# ASLRef selects DEV when no revision flag is supplied.
ASLREF_VERSION_dev :=
STDLIB_ASL_ASTS := $(addsuffix -ast.lsp,$(addprefix stdlib-,$(STDLIB_VERSIONS)))
STDLIB_PRIM_ASTS := $(addsuffix -prim-ast.lsp,$(addprefix stdlib-,$(STDLIB_VERSIONS)))
STDLIB_ASTS := $(STDLIB_ASL_ASTS) $(STDLIB_PRIM_ASTS)

# Load empty.asl in ASLv0 mode to include the ASLv0 compatibility library.
$(STDLIB_ASL_ASTS): stdlib-%-ast.lsp: empty.asl Makefile
	$(ASLREF) $(ASLREF_VERSION_$*) --print-lisp --no-exec --no-primitives -0 $< > $@

$(STDLIB_PRIM_ASTS): stdlib-%-prim-ast.lsp: empty.asl Makefile
	$(ASLREF) $(ASLREF_VERSION_$*) --print-lisp --no-exec -0 $< > $@

.DELETE_ON_ERROR:
.PHONY: clean all asts top.cert

asts: $(STDLIB_ASTS)

top.cert: $(STDLIB_ASTS)
	$(CERT_PL) top

clean:
	rm -f $(STDLIB_ASTS)
	clean.pl .
