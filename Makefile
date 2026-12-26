# Build one ordinary relocatable object per selected field.
CC = cc
PYTHON ?= python3
export CC FIELD IMPL CPU PIN CORE TESTS SEED CASE OFFLINE
export PYTHONDONTWRITEBYTECODE := 1

LAYOUT = $(if $(filter 1,$(ISOLATED)),--isolated,)
HOL_DIR = verification/hol-light/p25519/turn_fold

.NOTPARALLEL:
.PHONY: all list test test-all bench bench-quick bench-all bench-check check-ct \
        valgrind welch verify verify-artifacts proof report check-public clean clean-deps

all:
	@$(PYTHON) scripts/tasks.py build

list test valgrind welch:
	@$(PYTHON) scripts/tasks.py $@

test-all: test
check-ct: valgrind welch

bench:
	@$(PYTHON) scripts/benchmark.py $(LAYOUT)
	@$(PYTHON) scripts/report.py

bench-quick:
	@$(PYTHON) scripts/benchmark.py --quick $(LAYOUT)
	@$(PYTHON) scripts/report.py

bench-all:
	@$(PYTHON) scripts/benchmark.py --external $(if $(filter 1,$(QUICK)),--quick,) $(LAYOUT)
	@$(PYTHON) scripts/report.py

bench-check:
	@$(PYTHON) scripts/benchmark.py --check-only

report:
	@$(PYTHON) scripts/report.py $(INPUT) $(if $(OUTPUT),--output "$(OUTPUT)",) \
		$(if $(filter 1,$(COMPLETE)),--complete,) $(if $(filter own,$(COMPLETE)),--complete-own,)

verify-artifacts:
	@$(PYTHON) scripts/verify_artifacts.py

verify: verify-artifacts
	@$(PYTHON) scripts/verify_benchmarks.py
	@$(PYTHON) -m unittest discover -s $(HOL_DIR)/tools
	@$(PYTHON) -m unittest discover -s tests

proof: verify-artifacts
	@$(HOL_DIR)/do replay

check-public:
	@$(PYTHON) scripts/check_public.py

clean:
	$(RM) -r build bench-build/objects bench-build/binaries

clean-deps:
	$(RM) -r bench-build/sources bench-build/cache
