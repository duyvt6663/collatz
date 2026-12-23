.PHONY: all check pdf preprint bundle short-bundle
PYTHON ?= python3
TEX = pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=.build
ANCILLARY = check_windows.py test_illustrations.py certify.py contacts.py outlets.py scale.py lifts.py test_scale.py crossings.py dyadic.py framework.py gaps.py mergers.py pairs.py saving.py transfer.py trits.py verify.py visits.py \
	test_contacts.py test_crossings.py test_dyadic.py test_framework.py test_gaps.py test_preprint.py test_saving.py test_transfer.py test_trits.py
WARN = Overfull|undefined references|undefined citations|multiply defined|Rerun to get|LaTeX Warning|Package .* Warning

all: check preprint pdf

check:
	$(PYTHON) -I -B check_windows.py
	$(PYTHON) -I -B contacts.py
	$(PYTHON) -I -B outlets.py
	$(PYTHON) -I -B scale.py
	$(PYTHON) -I -B lifts.py
	$(PYTHON) -I -B certify.py
	$(PYTHON) -I -B crossings.py
	$(PYTHON) -I -B dyadic.py
	$(PYTHON) -B framework.py
	$(PYTHON) -B verify.py
	$(PYTHON) -B mergers.py
	$(PYTHON) -B visits.py --check
	$(PYTHON) -B -m unittest discover -q

pdf:
	mkdir -p .build
	$(TEX) main.tex
	$(TEX) main.tex
	@if grep -q 'Rerun to get' .build/main.log; then $(TEX) main.tex; fi
	@if grep -E '$(WARN)' .build/main.log; then exit 1; fi
	cp .build/main.pdf main.pdf

preprint:
	mkdir -p .build
	$(TEX) preprint.tex
	$(TEX) preprint.tex
	@if grep -E '$(WARN)' .build/preprint.log; then exit 1; fi
	cp .build/preprint.pdf preprint.pdf

bundle: pdf
	$(PYTHON) -I -B -c "import sys; from zipfile import ZipFile, ZIP_DEFLATED; z = ZipFile('.build/synchronized-pairs-source.zip', 'w', ZIP_DEFLATED); z.write('main.tex'); z.write('ancillary.md', 'anc/README.md'); [z.write(f, 'anc/'+f) for f in sys.argv[1:]]; z.close()" $(ANCILLARY)

short-bundle: preprint
	$(PYTHON) -I -B -c "from zipfile import ZipFile, ZIP_DEFLATED; z = ZipFile('.build/persistence-source.zip', 'w', ZIP_DEFLATED); z.write('preprint.tex'); z.write('certify.py', 'anc/certify.py'); z.close()"
