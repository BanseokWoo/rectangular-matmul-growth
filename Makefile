.PHONY: pdf verify cache check
pdf:
	tectonic R3.tex

cache:
	cd lean && lake exe cache get

verify:
	cd lean && lake build R3 R3ThreeTenths Sanity
	cd lean && lake env leanchecker -v R3
	cd lean && lake env leanchecker -v R3ThreeTenths
	cd lean && lake env leanchecker -v Sanity
	python3 tools/axioms.py

check: pdf
	python3 tools/check.py
