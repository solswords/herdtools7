PYTHON ?= python3
ARGS ?=

.PHONY: all test check clean
all: test

test:
	$(PYTHON) run.py $(ARGS)

check:
	$(PYTHON) -m unittest discover -s . -p 'test_*.py'

clean:
	rm -rf _build
