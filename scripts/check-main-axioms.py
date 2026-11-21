"""Validate the exact main theorem's axiom report after a successful Lean command."""
import pathlib
import re
import sys

source = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
if "error:" in source:
    raise SystemExit("FAIL: Lean reported an error")
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", source)
reports += [(name, "") for name in re.findall(r"'([^']+)' does not depend on any axioms", source)]
if len(reports) != 1 or reports[0][0] != "SchurFormal.main_result":
    raise SystemExit("FAIL: expected exactly the main theorem's axiom report")
used = {name.strip() for name in reports[0][1].split(",") if name.strip()}
if not used <= {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit(f"FAIL: forbidden axioms: {sorted(used)}")
print("PASS: SchurFormal.main_result uses only " + ", ".join(sorted(used)))
