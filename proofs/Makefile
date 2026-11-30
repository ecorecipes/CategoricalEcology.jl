.PHONY: build cache audit check-fixtures clean

LIB := CategoricalEcologyProofs

cache:
	lake exe cache get

build:
	lake build --wfail

audit:
	@mkdir -p .lake
	@lake env lean Audit.lean > .lake/audit.log 2>&1 || { cat .lake/audit.log; exit 1; }
	@cat .lake/audit.log
	python3 scripts/audit.py .lake/audit.log

check-fixtures:
	lake build check_certificate
	sh scripts/check_fixtures.sh

clean:
	rm -rf .mdgen_tmp
