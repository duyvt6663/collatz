.PHONY: all check pdf
PYTHON ?= python3
TEX = pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=.build

all: check pdf

check:
	$(PYTHON) -B verify.py
	$(PYTHON) -B mergers.py
	$(PYTHON) -B visits.py --check
	$(PYTHON) -B -m unittest -q test_transfer test_saving test_trits test_gaps

pdf:
	mkdir -p .build
	$(TEX) main.tex
	$(TEX) main.tex
	@if grep -E 'Overfull|undefined references|undefined citations|multiply defined|Rerun to get' .build/main.log; then exit 1; fi
	cp .build/main.pdf main.pdf
