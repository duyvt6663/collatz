.PHONY: all check pdf preprint bundle
PYTHON ?= python3
TEX = pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=.build

all: check preprint pdf

check:
	$(PYTHON) -I -B certify.py
	$(PYTHON) -B -m unittest -q test_preprint
	$(PYTHON) -I -B dyadic.py
	$(PYTHON) -B -m unittest -q test_dyadic
	$(PYTHON) -B verify.py
	$(PYTHON) -B mergers.py
	$(PYTHON) -B visits.py --check
	$(PYTHON) -B -m unittest -q test_transfer test_saving test_trits test_gaps

pdf:
	mkdir -p .build
	$(TEX) main.tex
	$(TEX) main.tex
	@if grep -q 'Rerun to get' .build/main.log; then $(TEX) main.tex; fi
	@if grep -E 'Overfull|undefined references|undefined citations|multiply defined|Rerun to get' .build/main.log; then exit 1; fi
	cp .build/main.pdf main.pdf

preprint:
	mkdir -p .build
	$(TEX) preprint.tex
	$(TEX) preprint.tex
	@if grep -E 'Overfull|undefined references|undefined citations|multiply defined|Rerun to get|LaTeX Warning|Package .* Warning' .build/preprint.log; then exit 1; fi
	cp .build/preprint.pdf preprint.pdf

bundle: preprint
	$(PYTHON) -I -B -c "from zipfile import ZipFile, ZIP_DEFLATED; z = ZipFile('.build/synchronized-pairs-source.zip', 'w', ZIP_DEFLATED); z.write('preprint.tex'); z.write('certify.py', 'anc/certify.py'); z.close()"
