.PHONY: verify formal numeric listing typeset

PYTHON ?= python3
TEXFLAGS = -no-shell-escape -interaction=nonstopmode -halt-on-error

verify: formal numeric listing

formal:
	coqc --version
	cd Proofs && coqc -q Steps.v
	cd Proofs && coqc -q Corrections.v
	cd Proofs && coqc -q Gap.v
	cd Proofs && coqc -q Result.v
	cd Proofs && coqc -q Refined.v
	cd Proofs && coqc -q Sharp.v
	cd Proofs && coqchk -silent -o Result Sharp

numeric:
	$(PYTHON) -u Verification/audit.py

# Appendix C is self-contained. Check that its program is byte-for-byte current.
listing:
	@awk 'index($$0,"\\end{lstlisting}") { copycode=0 } copycode { print } index($$0,"\\begin{lstlisting}[language=Python]") { copycode=1 }' Manuscript/harmonic-remainder.tex | cmp - Verification/audit.py
	@echo "Appendix C matches Verification/audit.py."

typeset:
	cd Manuscript && pdflatex $(TEXFLAGS) harmonic-remainder.tex
	cd Manuscript && pdflatex $(TEXFLAGS) harmonic-remainder.tex
