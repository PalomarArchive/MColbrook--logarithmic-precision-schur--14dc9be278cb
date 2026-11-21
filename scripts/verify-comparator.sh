#!/usr/bin/env bash
set -euo pipefail

# Adapted from PalomarTemplate/scripts/verify-comparator.sh, checked 2026-11-20.
# Local comparison only. Palomar supplies its own protected verification pipeline.
cd "$(dirname "$0")/.."
if [ "$#" -gt 1 ]; then
  echo 'usage: bash scripts/verify-comparator.sh [comparator.json]' >&2
  exit 2
fi
source_config=${1:-comparator.json}
for command in bwrap lake lean python3; do
  command -v "$command" >/dev/null 2>&1 || { echo "Missing $command" >&2; exit 1; }
done
prefix=$(lean --print-prefix)
if [ -n "${SCHUR_NANODA_THREADS:-}" ]; then
  chmod u+x scripts/nanoda-workers.py
fi
for command in lake leanexport leanchecker nanoda_bin; do
  [ -x "$prefix/bin/$command" ] || { echo "Missing pinned tool $command" >&2; exit 1; }
done
temporary_config=$(mktemp "${TMPDIR:-/tmp}/schur-comparator.XXXXXX")
trap 'rm -f "$temporary_config"' EXIT
python3 - "$source_config" "$temporary_config" "$prefix" <<'PY'
import json
import os
import pathlib
import sys

source, destination, prefix = sys.argv[1:]
configuration = json.loads(pathlib.Path(source).read_text(encoding="utf-8-sig"))
if not isinstance(configuration, dict) or "external_kernels" in configuration:
    raise SystemExit("Submit the plain comparator.json without external_kernels")
configuration.pop("enable_nanoda", None)
configuration["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"]}
workers = os.environ.get("SCHUR_NANODA_THREADS")
if workers:
    if not workers.isdigit() or not 1 <= int(workers) <= 128:
        raise SystemExit("SCHUR_NANODA_THREADS must be an integer in [1,128]")
    adapter = pathlib.Path("scripts/nanoda-workers.py").resolve()
    configuration["external_kernels"]["nanoda"] = [str(adapter), f"{prefix}/bin/nanoda_bin", workers]
if os.environ.get("PALOMAR_LOCAL_CONRON") == "1":
    checker = pathlib.Path(prefix) / "bin/con-ron"
    if not checker.is_file():
        raise SystemExit("Bundled ConRon is unavailable")
    configuration["external_kernels"]["con-ron"] = [str(checker), "--verified"]
pathlib.Path(destination).write_text(json.dumps(configuration, indent=2) + "\n", encoding="utf-8")
print("Local full-main comparison with the pinned Lean and NanoDa checkers.")
if workers:
    print(f"Local scheduling override: NanoDa {workers} workers; all other checker settings preserved.")
print("Palomar's production verifier performs its own protected checks and ConRon replay.")
PY
lake exe cache get
lake comparator --config "$temporary_config"
