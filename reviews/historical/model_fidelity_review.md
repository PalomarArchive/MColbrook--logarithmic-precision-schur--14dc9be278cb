# Review of `Schur/Model.lean`

**Reviewer:** AI agent `/root/experiment_protocol_review`.

**Date:** 19 November 2026.

**Scope:** independent reading of the 300-line `lean/Schur/Model.lean` against
the current source snapshot and `lean/SPECIFICATION.md`. No Model, manuscript,
implementation or experiment files were changed. No Lean build was run by
this reviewer.

**Proof status:** `MainTheorem` remains a proposition definition. This review
does not prove it or approve a claim of completed formal verification.

## Verdict

The core advertised target is faithfully represented. I found no hidden
`MainCorrect` assumption, substituted eigenvalue-only result, conditional
good-input promise, expected-time replacement, or removal of failed tapes
from the probability denominator.

There are explicit strengthenings and model choices that must be proved or
documented. None is automatically a defect, but their presence is not a proof
that the source algorithm meets them. No mandatory weakening of the current
target is recommended.

## 1. Target and domains

At lines 288–298, the order is

```
PrimitiveRoundingCorrect and RequestCoverage and
exists one P and C>0,
for every n>0, delta,p in (0,1/2),
every valid dyadic encoding kDelta,kFailure,
every A with spectralNorm A<=1: ...
```

The program and common constant precede all inputs. The exponent of the
logarithm is exactly two in `operationCap` (242–243). Its arguments are the
original real `delta,p`, not their encoded approximations. The precision cap
is the same constant times `logarithmicScale n delta p`.

No diagonalizability, simplicity, eigenvalue-gap or conditioning promise is
added. `n=1` is included and must be proved separately by the actual witness.
Quantifying all valid encodings is consistent with the strict factor-two
dyadic bridge in the source. The strict interval selects the usual downward
dyadic value, and `RequestCoverage` prevents a vacuous specification with no
valid input encodings.

Both `PrimitiveRoundingCorrect` and `RequestCoverage` are goals in the final
conjunction, not hypotheses proving the algorithm by assumption. They still
need actual proofs.

## 2. Exact original-input and joint-output requirements

`GoodOutput` (262–267) compares stored outputs with the original mathematical
matrix `A`. It conjoins the reconstruction and orthogonality inequalities on
the same tape, at the original real `delta`. It does not replace them by
Frobenius norms, an eigenvalue guarantee or a perturbation of `A`.

`UpperTriangular` (227–228) uses exact zero equality for entries with `j<i`.
`RunWithinBounds` requires this on every tape, even when the residual event
fails. Stored `Q` is not required to be exactly unitary, which is correct.

The interleaved output layout at 230–237 differs from the older upstream
layout, but it does not change the mathematical statement. The witness must
store its two matrices in this layout or carry out a finite conversion.

## 3. All executions, finite bits and work

`RunWithinBounds` (247–259) requires the state after `budget` steps to be
halted. Faults are absorbing and are not a permitted substitute for that
halted state. Thus a proof must show that all ordinary exceptional numerical
paths branch to a dummy `(I,0)` return, rather than enter an unhandled machine
fault.

All running instructions cost one at 204–211, including random-bit and
control instructions. The evaluator only inspects a tape entry when
`usedBits<cap`, and increments by one at each random draw. Consequently the
model can support a proved finite-bit cap no larger than its instruction
budget. Such a bound is not an extra probabilistic promise.

The numerical inequality `executionCost ... budget<=budget` is redundant for
this particular 0/1 per-step charge. The substantive work condition is the
required halt by the stated budget. This is not a weakness because the cap
is applied to every tape and all active steps cost one.

`successProbability` (269–273) is the uniform fraction over all full tapes
of that deterministic length. Unused bits merely pad the finite experiment.
The target does not condition on successful halting, retained samples or
successful certificates. `GoodOutput` alone does not test halted status, but
the separate all-tape `RunWithinBounds` conjunct requires it for every tape,
so this does not create a loophole in `MainTheorem`.

## 4. Operational input, arithmetic and exponent boundary

Only `matrixInput` (184–187) can read `A`, and it applies `roundBits` at the
already selected precision. `inputReal` (113–120) has the correct row-major
real/imaginary component indexing and returns zero out of range.

Real arithmetic and square root always round their results. Division and
square-root domain errors fault explicitly. No inverse, Gaussian, matrix-sign,
eigensolver, exact matrix comparison or exact transcendental instruction was
introduced. `Real.log`, `Int.floor` and `Real.sqrt` inside primitive semantics
are semantic mathematical operations, not general exact-real instructions
available to a program.

The binary scale is an unrestricted integer. There is no instruction that
extracts its bits into a natural register or treats them as a significand.
Comparisons inspect the values of stored rounded floats, as required by the
arithmetic model. This faithfully states the sufficient-exponent-range
abstraction, not a bit-complexity bound for its physical implementation.

### Rounding rule

The implementation at 41–45 uses nearest rounding with upward half ties.
This is candidly distinguished from the C# and Python ties-to-even convention
at 15–16. The main theorem's stated relative-error model permits such a
nearest rule. It is therefore acceptable for an existence theorem in that
model, but cannot support a claim that the compiled ties-to-even execution
has itself been formally simulated.

If verification of those exact software outputs is intended, either change
the primitive to ties to even and prove its properties, or prove an explicit
correspondence strong enough for the claimed result. Numerical equality of
the two rules at most inputs is not such a correspondence.

`PrimitiveRoundingCorrect` (276–279) is a substantive unproved obligation.
Further helper theorems are also needed for exact zero, exactly representable
dyadics, signs and power-of-two scalings. A relative-error inequality alone
does not imply these exact identities. The concrete definition makes them
appropriate proof goals rather than new assumptions.

## 5. Explicit strengthenings and remaining modelling choices

### Control words and total instruction cost

The source bounds arithmetic/random-bit work and describes finite parameter
setup on logarithmically sized integers. The model additionally charges every
control instruction and constrains every natural register at every inspected
state to at most `C*logarithmicScale` bits (254–255).

These are genuine additional implementation obligations. They strengthen the
existential target rather than weaken it. Proving the source witness meets
them is necessary before citing the new target as proved. They are plausible
for the index/loop/parameter data in the source, but are not established by
their appearance in `RunWithinBounds`.

`naturalArithmetic` uses exact integer operations at unit cost. On executions
covered by the target, all its operands and stored results are bounded by
the natural-register condition. This limits stored control precision, but
the resulting model remains a unit-cost bounded-word RAM abstraction. It is
not a Turing bit-time estimate. The review should retain this interpretation
and prove the concrete program's control-data bounds, rather than claim that
the model alone proves a general equivalence with every floating-point model.

### Precision selection

`selectPrecision` can succeed once and requires at least two bits. The final
cap and once-only selection together bound the selected precision throughout
the run. This meets the advertised uniform-within-run requirement. The
restriction to at least two bits is harmless for the source's sufficient
schedule and scalar branch.

The model permits random bits before precision selection, so the selected
precision could in principle differ between tapes. The source's concrete
schedule chooses it a priori from the finite controls. This is not a defect
in the abstract existence/cap theorem, but the witness-correspondence proof
must show the actual intended deterministic selection before numerical work.
Add a deterministic precision-selector clause only if the frozen Challenge
is intended to state that stronger algorithm-specific property explicitly.

### Spectral norm

The displayed `spectralNorm` is the intended induced Euclidean unit-ball
supremum. Its required norm laws and agreement with mathematical operator
norm must be proved, including nonemptiness and boundedness of the finite
matrix action's image. This cannot be replaced by an assumption that a
library norm instance has the desired meaning.

## 6. Required actions before the statement can support a completed claim

There is no core domain, quantifier, probability or structural-triangularity
fix forced by this reading. Required proof and delivery actions are:

1. Prove the concrete rounding and request-coverage conjuncts.
2. Supply an actual uniform finite program and prove its all-path control,
   precision, halt, work, dummy-return and output-format obligations.
3. Prove its numerical and probabilistic correctness without an assumption
   containing the Schur guarantee.
4. Recover the same universal constant for total work and every word cap,
   including the scalar case and the original-request dyadic bridge.
5. State that ties-up semantics proves the abstract nearest-rounding theorem,
   or strengthen the software-correspondence claim only after proving it.
6. Keep `MainTheorem` as an unproved specification until an unconditional
   theorem with that type and the permitted transitive axioms is present.

## 7. Challenge/Solution packaging warning

The proposed self-contained Challenge copy cannot define the same fully
qualified model constants and then be imported alongside `Schur.Model`, as
that duplicates declarations. Copying them into a different namespace also
creates distinct structure types, so equality of the two complete targets is
not automatically a one-line `rfl` check.

The harness must therefore specify either a separate-file extraction/checking
procedure for the self-contained Challenge, or a shared canonical Model for
the formal Solution typecheck, with a justified correspondence to the
self-contained Challenge. A statement comparator does not prove either side.

An intentional Challenge-only `main_result` hole must remain isolated. The
Solution must not import or invoke that declaration. The final axiom audit
must target the **actual Solution theorem**, not only `MainTheorem : Prop`
or an equality between proposition definitions.
