# Proof map

The compared declaration is `SchurFormal.main_result : MainTheorem` in
`Solution.lean`. Its statement is independently reproduced in `Challenge.lean`.
The paper's main theorem is retained as an exact excerpt in
`sources/paper-main-theorem.tex`.

## What is quantified

One finite `Program` and one positive real constant precede all inputs. The
statement covers every positive integer `n`, every complex `n` by `n` matrix
with Euclidean spectral norm at most one, every `delta,p` in `(0,1/2)`, and
every valid conservative dyadic encoding of those requests. The encoding is
`x/2 < 2^(-k) <= x`, and existence of such an encoding is proved.

The computation has a finite independent fair-bit tape. Each running
instruction costs one. The instruction set supplies rounded scalar
arithmetic, square root, comparisons, memory and input access, exact natural
control operations, and one-bit draws. It supplies no Gaussian, QR, inverse,
eigenvalue or matrix-function oracle.

`RunWithinBounds` requires halting, fixed precision, exact triangularity and
bounded actual control words on every tape. `GoodOutput` combines the residual
and orthogonality estimates on one event against the original matrix.
`successProbability` counts that event under the uniform finite-tape law.

## Main proof layers

| Purpose | Main modules |
| --- | --- |
| Concrete rounding and matrix norm | `Rounding`, `SpectralNorm`, `StorageInvariant` |
| Newton convergence and perturbations | `ScalarOrbit`, `ScalarCount`, `MatrixNewton`, `MatrixRationalNewton` |
| Regularisation and failure estimates | `GaussianConditioning`, `GaussianGap`, `GaussianConfidenceRegularization`, `DetectorBudget` |
| Finite sampling and adaptive range estimates | `SamplerPrescribed`, `GaussianInitialCoupling`, `GaussianCappedRange`, `AdaptiveHistory` |
| Explicit requests and schedule | `RequestSchedule`, `PrecisionSchedule`, `RequestedVMHypotheses`, `RequestedFailureLedger` |
| Concrete finite program | `MainProgram`, `LocalSplitProgram`, `BFSActualPrograms` |
| Numerical correctness against the original input | `MainSourceEventCorrectness`, `MainEventGoodOutput` |
| Whole-execution probability budget | `MainExecutionTrace`, `MainTraceSuccessProbability` |
| Every-execution halting, storage and word bounds | `MainAllPathsRun` |
| Linear precision and squared-logarithm work | `MainCostEnvelope`, `RequestGrowthTransfer` |
| Closed certificate and theorem assembly | `MainGuarantees`, `MainTheoremAssembly`, `Solution` |

The table lists modules under `Schur/` and the root module `Solution.lean`.
The repository includes their complete local import closure.

The final `main_encoded_guarantees` has no supplied accuracy, probability,
range-trace or termination hypothesis. It discharges these obligations for
the concrete `mainProgram`. `encoded_main_guarantees_imply_main` transfers the
conservative encodings to all real requests and chooses the universal
constant before the inputs.

## Limits of the formalisation

The model permits unrestricted binary exponents and specifies upward half
ties. A finite hardware exponent range, ties-to-even equivalence, bit
complexity and an end-to-end refinement of the numerical software are outside
this result. The experiments were neither changed nor used as proof evidence.

The Gaussian gap proof establishes coefficient 2304. With the existing
schedule its complete failure ledger is at most `31*p/32`, so the final
`1-p` conclusion follows. The paper's sharper intermediate coefficient 576
and `5*p/8` ledger are not part of the formal verification claim.

The mathematical statement has passed a separate AI fidelity review. The
complete submission has also passed Lean Comparator, including full NanoDa
and Lean default-kernel verification. The local run used 32 NanoDa workers
without changing the proof, allowed axioms or checker semantics.
