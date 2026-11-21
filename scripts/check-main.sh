#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -n 65536
mkdir -p verification/local
python3 scripts/check-package.py --output verification/local/package-check.json
lake exe cache get
lake build Schur Solution Challenge
lake env lean verification/FullMainAxioms.lean | tee verification/local/main-axioms.log
python3 scripts/check-main-axioms.py verification/local/main-axioms.log | tee verification/local/main-axiom-policy.log
bash scripts/verify-comparator.sh comparator.json | tee verification/local/main-comparator.log
