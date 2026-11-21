# Schur decomposition with logarithmic precision in cubic time up to squared logarithmic factors

This repository contains a Lean proof of the main theorem of Matthew J.
Colbrook's paper on Schur decomposition with logarithmic precision. The proof
constructs one finite randomised program and a universal constant, valid for
every positive matrix dimension and every requested tolerance and failure
probability in `(0,1/2)`.

For a complex matrix `A` with spectral norm at most one, the program uses
`O(log(n/(delta*p)))` significand bits and
`O(n^3*log(n/(delta*p))^2)` unit instructions. Every execution terminates within
the stated bound and stores an exactly upper triangular `T`. Jointly with
probability at least `1-p`,

```text
||A - Q T Q*||_2 <= delta     and     ||Q* Q - I||_2 <= delta.
```

Both errors refer to the original input. The program imposes no
diagonalisability or eigenvalue-separation assumption. Every random-bit draw
and control instruction counts as work. The theorem also bounds the actual
natural control-word lengths logarithmically.

## The statement and proof

- [Challenge.lean](Challenge.lean) independently states the complete result
  and imports Mathlib alone. Its final `sorry` is the deliberate comparison hole.
- [Solution.lean](Solution.lean) proves `SchurFormal.main_result`. It does not
  import Challenge.
- [Schur/Model.lean](Schur/Model.lean) defines the arithmetic model and the same
  theorem statement.
- [PROOF.md](PROOF.md) maps the mathematical and operational proof.
- [reviews/main-theorem-fidelity.md](reviews/main-theorem-fidelity.md) compares
  the formal theorem with the paper.

Only `propext`, `Classical.choice` and `Quot.sound` may support the result.
There are no proof holes, custom axioms or native-execution trust in Solution's
local proof dependency closure.

## Scope and checking status

The exact submission proof passed the full Lean build, the three-axiom audit,
and Lean Comparator against the independent Challenge. Both NanoDa and Lean's
default kernel accepted the full exported proof. The local run used 32 NanoDa
workers, changing only scheduling. No proof source changed during the checks.
Exact commands, output and scope are in
[verification/README.md](verification/README.md).

The arithmetic model allows unrestricted binary exponents and rounds half
ties upward. The result is a unit-operation theorem. It does not certify a
bounded hardware exponent format, bit complexity or the experimental Python
and compiled programs. The formal proof uses an intermediate Gaussian gap
coefficient of 2304, rather than the paper's 576. The unchanged schedule gives
failure at most `31*p/32 < p`, preserving the paper's main theorem. These sharper
intermediate paper estimates are not claimed as Lean results.

## Reproduction

The project pins Lean and Mathlib `v4.35.0-rc3`, with exact dependency revisions
in `lake-manifest.json`. On Linux, install the pinned Lean toolchain, Git,
Python 3.10 or later and bubblewrap. Then run:

```bash
python3 scripts/check-package.py --output verification/package-check.json
lake exe cache get
lake build
bash scripts/check-main.sh
```

The last command builds the statement and proof, inspects the main theorem's
transitive axioms, and runs Comparator with Lean and NanoDa. It can take
substantial time. `PALOMAR_LOCAL_CONRON=1 bash scripts/check-main.sh` additionally
uses the toolchain's bundled ConRon. Palomar uses its own pinned verification
pipeline and an updated ConRon replay, so a local check is not a claim of
registration or acceptance.

On a machine with enough memory, `SCHUR_NANODA_THREADS=32 bash scripts/check-main.sh`
uses 32 NanoDa checking workers. The optional adapter changes only the generated
worker count and executes the same pinned checker. Without that environment
setting, the toolchain's default of four workers is retained.

For the separate metadata-schema check, install
`scripts/requirements.txt` in a Python virtual environment and run
`python3 scripts/verify-metadata.py`.

The [Proof checks workflow](.github/workflows/ci.yml) can be started manually
from GitHub Actions. Its full Comparator run is optional.

## Submission

The Lean project, `comparator.json` and `formalization.yaml` are at the repository
root. [SUBMISSION.md](SUBMISSION.md) documents the checks and the fields for
the [Palomar submission form](https://submit.palomar-registry.org/).

The proof development and separate reviews were AI-assisted under the author's
direction. Review scope and authorship overlap are disclosed in `reviews/` and
`formalization.yaml`. No independent human review is claimed.

Licensed under Apache-2.0. See [LICENSE](LICENSE), [NOTICE](NOTICE) and
[ATTRIBUTION.md](ATTRIBUTION.md).
