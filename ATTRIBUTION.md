# Sources and attribution

The mathematical source is Matthew J. Colbrook's manuscript on Schur
decomposition with logarithmic precision. The exact main theorem excerpt is
in `sources/paper-main-theorem.tex`. The formalisation preserves its complete
main claim, using a different proved intermediate Gaussian constant as
explained in `PROOF.md`.

The operational statement design adapts the IE-08 finite-register statement
in [Townsend's OpenProblemsInNLA repository](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/lean-statements/NLA/Statements/IE08.lean),
including its [finite floating-point machine](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/lean-statements/NLA/Computation/FiniteFloatMachine.lean).
That source gives a statement, not a completed proof of the present theorem.
This development adds a requested confidence input, exact squared-logarithm
work and proved logarithmic control-word bounds.

Mathlib is pinned to `v4.35.0-rc3`. Imported proofs include dyadic existence
(`exists_mem_Ico_zpow`), square-root bounds (`Real.sqrt_le_iff`), measure union
bounds (`MeasureTheory.measure_union_le`), complex scalar identities
(`Complex.sq_norm`, `norm_div`, `norm_pow`), contour constants
(`Real.pi_gt_three`, `Real.pi_pos`), and Euclidean operator-norm results
(`Matrix.toEuclideanCLM`, `ContinuousLinearMap.sSup_unitClosedBall_eq_norm`).
Unitary norm identities, integer interval cardinalities, integration and
Gaussian-measure results are also imported. These are proved library results.
The mathematical and operational Schur proof was developed here, rather than
copied from an existing Lean proof of this algorithm.

Mathlib retains its Apache-2.0 licence and contributor attribution. Its exact
dependency revisions are in `lake-manifest.json`.

The local Comparator wrapper is adapted from the official
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh),
with its default external-kernel set matching the current mandatory local
Lean/NanoDa phase. Palomar's production verifier supplies its own protected
configuration, checker pins and ConRon replay.

The proof and checking helpers were developed with OpenAI Codex assistance
under the author's direction. Separate AI reviews identify their scope and
authorship overlap. They are not human peer review or registry acceptance.

The repository licence applies to this formalisation snapshot. Cited sources
and external dependencies retain their respective licences.
