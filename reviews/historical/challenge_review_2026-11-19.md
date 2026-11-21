# Challenge source review — AI-generated

Reviewed by a Codex review agent on 19 November 2026. This is a source-level
Challenge review, not a Lean build, an elaborated-declaration comparison,
independent-kernel replay or Palomar acceptance. The reviewer did not author
the main Challenge or Model. The same agent previously prepared the original
four-target component Challenge and configuration, so that portion is a
source-equivalence recheck, not an external independent review of its own work.
The four added scalar/work targets were authored separately and are reviewed
here against their actual sources. No human review is claimed.

## Outcome

No blocking source-level Challenge defect was identified in the inspected
files. The main Challenge is an exact copy of the current Model with one
deliberate headline theorem hole. The eight component Challenge statements and
their five copied custom definitions match the actual proof sources. Neither
Solution root imports a Challenge.

**The main Schur theorem remains unproved.** `Solution.lean` supplies no
`SchurFormal.main_result`. Component correctness, a compiled model or an
axiom report for a target definition cannot replace that missing proof.

## 1. Files and comparison method

The review inspected `Challenge.lean`, `ComponentChallenge.lean`,
`Solution.lean`, `ComponentSolution.lean`, `Schur.lean`, `Schur/Model.lean`,
the five component proof files and both Comparator configurations.
A Python source check read UTF-8 text, with ordinary newline normalization,
and compared complete strings or declaration headers rather than checking
only filenames or status comments.

For the main Challenge, removing exactly this inserted block made the
remaining file character-for-character equal to `Schur/Model.lean`:

```lean
/-! Comparator statement hole only. Solution never imports this module. -/

theorem main_result : MainTheorem := by
  sorry
```

There was exactly one such insertion. No definition, hypothesis, arithmetic
operation, probability expression or work/precision formula differed in this
source comparison. This does not assert identity of elaborated exports.
Comparator must still check those under the selected toolchain.

For the component Challenge, the complete theorem type text, ignoring only
whitespace, matched the source for all configured names:

| Compared name, in namespace `SchurFormal` | Actual proof source |
| --- | --- |
| `explicitTotalFailureBound` | `Schur/ProbabilityBudget.lean` |
| `measure_five_budget_lt_request` | `Schur/ProbabilityBudget.lean` |
| `exists_dyadicRequests` | `Schur/DyadicRequests.lean` |
| `halfNewtonLedger_le` | `Schur/NumericConstants.lean` |
| `scalarNewton_iterate_formula` | `Schur/ScalarNewton.lean` |
| `scalarNewton_iterate_error_le` | `Schur/ScalarNewton.lean` |
| `cubicPartitionBound` | `Schur/WorkBound.lean` |
| `cappedNumericalWork_le` | `Schur/WorkBound.lean` |

The exposed declarations and bodies of `totalFailureBound`, `scalarNewton`,
`scalarCayley`, `scalarInverseCayley` and `cappedNumericalWork` also matched
exactly, including their computability annotations. Their bodies are not
permitted definition holes: `definition_names` is empty. The
dyadic component target is the existence theorem, whose statement does not
mention the choice-based `dyadicRequest` definition. That definition therefore
does not need to be copied into this component Challenge.

The added Newton claims concern exact complex scalars with positive real
part. The identity retains the iteration exponent `2 ^ j`, and the error
bound retains the norm power and denominator `1 - ‖scalarCayley z‖ ^ (2 ^ j)`.
It is not a matrix or floating-point estimate. The partition claim is over
natural list entries. The capped-work claim retains all nonnegativity and
linear-cap hypotheses and the coefficient `3 * a * (a + 1)`. It does not
prove those caps or charge a concrete program's instructions. No substantive
weakening or extra hypothesis was introduced in the copied statements.

One minor stale comment remains in `ComponentSolution.lean`: it says “four
names”, although the configuration selects eight. This has no effect on the
declared types or import graph, but should be corrected in a prose cleanup.

## 2. Main target scope

The current `MainTheorem` proposition includes the following obligations.
They are conclusions to prove, not assumptions supplied to the theorem:

- `PrimitiveRoundingCorrect` for the concrete half-up round-to-nearest model.
- `RequestCoverage` for the exact dyadic request encoding.
- One finite program `P` and one positive universal constant `C`, chosen before
  dimension, requests, matrix or random tape.
- Every positive dimension and every real `δ,p` strictly between zero and
  one half, with valid encodings of both requests.
- Every complex input matrix with the defined induced Euclidean spectral
  norm at most one, without a spectral-gap or diagonalizability assumption.
- Halting, fixed bounded precision, bounded natural control registers and
  exact represented upper triangularity on every tape.
- An operation budget `floor(C*n^3*log(n/(δ*p))^2)` and mantissa bound
  `C*log(n/(δ*p))`. The work exponent is fixed at two.
- At least `1-p` success probability for both residual and orthogonality
  inequalities on the same run, against the original input matrix.

The matrix norm is explicitly defined as the supremum over the complex
Euclidean unit ball. The output uses represented stored components, and
triangularity is exact equality below the diagonal. Uniform probability is
the fraction of all finite bit tapes satisfying the joint `GoodOutput`
predicate. Random bits are consumed sequentially, one per random instruction.
The program has no call to this probability predicate or to the matrix-norm
definition as an oracle. Only `matrixInput` accesses the exact matrix and it
rounds the requested component before storage.

This source inspection found no reduction to constant confidence, an
existential work exponent, separate success events or an idealized exact
matrix-input instruction. The explicit bounded-control requirement is an
additional implementation obligation. Source correspondence still requires
proofs of the concrete operational semantics and the algorithm's refinement.
In particular, this review does not prove that `roundBits` has its advertised
relative-error property, that the norm definition has the needed analytic
lemmas, or that a suitable program exists.

## 3. Dependency policy and visibility

Both Challenges begin with `module`, directly import only specific Mathlib
modules, and use a `public section` for their advertised names. The current
main imports are `Analysis.Complex.Basic`, `LinearAlgebra.Matrix.ConjTranspose`,
`Analysis.SpecialFunctions.Log.Basic`, `Data.Nat.Bits` and `Data.Fintype.Pi`,
all with the `Mathlib.` prefix. The component imports are
`Analysis.Real.Sqrt`, `MeasureTheory.Measure.Basic`,
`Algebra.Order.Archimedean.Basic`, `Analysis.Complex.Basic` and
`Algebra.BigOperators.Group.List.Basic`, also all under `Mathlib.`.
Neither imports a custom
project module, a proof-development module, LeanCert, or another Challenge.
Custom definitions needed by the main statement are included directly.
Definition bodies used by the interface are marked `@[expose]` in the Model
copy, and `totalFailureBound` is exposed in the component Challenge.

This direct-import layout conforms to Palomar's Challenge isolation policy,
subject to authentication of the actual resolved canonical Mathlib dependency
closure. This local source review did not establish that dependency provenance
or inspect a registry-generated protected export.

The inspected import path is:

```text
Solution -> Schur -> Model and component modules
ComponentSolution -> Schur -> Model and component modules
Challenge -> canonical Mathlib submodules only
ComponentChallenge -> canonical Mathlib submodules only
```

The current `Schur` aggregate imports `Model`, `ProbabilityBudget`,
`DyadicRequests`, `NumericConstants`, `WorkBound`, `RequestEncoding` and
`ScalarNewton`, as well as `MachineSafety`. All local source import edges were
checked again after that expansion. No Solution/proof module imports either
Challenge. The Solution comments explicitly
disclose the missing main proof. Thus no intentional Challenge theorem hole
is reused as a Solution proof by the inspected source import structure.
An actual Comparator run must still exclude `sorryAx` and all other
non-permitted dependencies from the compared Solution closures.

At this updated inspection, the main Challenge had 309 physical lines and
13,963 bytes. The component Challenge had 101 lines and 3,650 bytes. Both are within the
1,000-line/100-KiB hard Challenge limits. The main Challenge exceeds the
300-line warning threshold. This is a warning, not a failed hard limit.

Sources: [official source requirements](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
[declaration-closure rules](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/docs/comparator-declaration-closure.md),
[Lean module visibility](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/#modules-and-visibility).
The development review also used the local file `palomar_requirements.md`.

## 4. Deliberate holes and outstanding checks

The main Challenge contains one deliberate theorem hole. The component
Challenge contains eight, exactly the configured component theorem names.
The two Solution roots contain none. These observations are source checks,
not a transitive axiom-closure result for compiled proofs. The permitted
axioms remain `propext`, `Classical.choice` and `Quot.sound`.

Required subsequent evidence includes:

1. Successful compilation of the current sources under the selected matching
   Lean/Mathlib toolchain.
2. Actual axiom-dependency output for the advertised component theorems.
3. Successful component Comparator checking with the correct declared types
   and permitted-axiom closures.
4. A complete proof of the full main theorem, followed by the separate main
   comparison and independent-kernel checks.
5. A genuinely independent mathematical fidelity review of the full statement
   and proof, including the finite-program refinement.

No main comparison can pass honestly while its Solution proof is absent.
A component pass is useful evidence only for those component declarations.

The parent reports successful Lean 4.35.0-rc3 compilation of the component
modules, with a final MachineSafety source fix being checked separately.
This reviewer did not run a Lean build or inspect the resulting compiler
logs. Those reports do not change the source-only nature of this review.

## 5. Metadata schema validation status

The explicit Codex runtime Python was inspected at the documented absolute
runtime path. `yaml`, `jsonschema` and `referencing` were all unavailable.
No default `python`, `python3` or `py` executable was found in the local shell.
Consequently no YAML parse/schema-validation result is claimed by this review.
The parent has since found both YAML and JSON-schema packages on the remote
host and will validate the uploaded metadata there. No local dependency was
installed just to obtain a result. The official schema command is:

```sh
check-jsonschema --schemafile \
  https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json \
  formalization.yaml
```

The incomplete main scope, pending component checks and unresolved root
license remain explicitly disclosed in the metadata. This review does not
turn that draft into a submission-ready or verified formalization record.

No Model, proof module, manuscript, numerical data or experiment was changed
by this review. Only this review document was updated.
