# Main-theorem fidelity audit

Reviewed on 20 November 2026 by a separate Codex AI agent in the same development session. This is an AI source review, not independent human certification. The reviewer inherited the development history and had access to earlier AI reviews, but inspected the current source directly rather than treating those reviews as proof evidence. Other agents in the same workflow authored the proof and its dependencies. Their authorship overlaps are disclosed in the retained development reviews. This audit does not independently rederive every lower mathematical lemma.

## Sources inspected

The direct comparison used the working manuscript `main.tex`, lines 47–64 and 684, and the development files `lean/Schur/Model.lean`, `lean/Challenge.lean`, `lean/Solution.lean`, `lean/Schur/MainGuarantees.lean`, `lean/Schur/MainTheoremAssembly.lean` and `lean/Schur/MainCostEnvelope.lean`. It also inspected the repaired `lean/Schur/MainSweepHeapResources.lean`, the existing full-Solution and focused ConRon logs, and the disclosed probability-constant differences. These are paths in the original development workspace. Within this submission repository, the Lean paths omit the initial `lean/` component.

No manuscript, canonical proof or numerical implementation was edited during the audit. No new Lean build, Comparator run or numerical experiment was launched for it.

## Statement agreement

No weakening of the paper's main theorem was found. The theorem at `main.tex:51–62` and `Schur/Model.lean:293` have the same substantive mathematical scope:

- One dimension-independent finite program and one positive universal constant are chosen before the input dimension, matrix, tolerance and failure request.
- Every integer dimension `n ≥ 1`, complex square matrix with induced Euclidean spectral norm at most one, and real requests `delta,p` in `(0,1/2)` are covered. There is no diagonalisation, conditioning, spectral simplicity or separation promise on the original input.
- The work cap is the floor of `C*n^3*log(n/(delta*p))^2`. The exponent is exactly two. Mantissa length is at most `C*log(n/(delta*p))`, with the same universal constant after enlargement.
- The residual and orthogonality inequalities form one event of probability at least `1-p`. Both use the exact matrices represented by stored entries, and the residual uses the original exact matrix `A`.
- Stored `T` is exactly upper triangular on every tape. Halting and resource bounds apply to every tape, including unsuccessful executions.

`RunWithinBounds` at `Schur/Model.lean:252` strengthens the operational detail of the paper's work claim. It bounds every actual natural register's `Nat.bits.length` at every execution prefix, and bounds stored real register and memory components by the selected precision. Natural control-word bounds are conclusions of the proof rather than restrictions silently imposed on machine states. Each running instruction costs one, including a single random-bit draw, rounded input access and exact control operation. Consequently the formal instruction bound covers the paper's arithmetic-operation count.

`GoodOutput` at `Schur/Model.lean:267` is the conjunction

```text
spectralNorm (A - Q*T*Q.conjTranspose) ≤ delta
spectralNorm (Q.conjTranspose*Q - I) ≤ delta.
```

`successProbability` is the cardinality ratio of this joint event under uniform finite fair-bit tapes. Exact triangularity and resource bounds are outside that event and therefore hold without a success assumption.

The exact control interface is explicit. `RequestEncoding` at `Schur/Model.lean:221` means `x/2 < 2^(-k) ≤ x`. The theorem includes coverage for every allowed real request and quantifies over every valid encoding. The program receives the exact natural exponents, consistently with the manuscript's exact-control convention at `main.tex:47` and its conservative rounding explanation at line 684. The final assembly transfers the encoded guarantees back to the original real requests in the correct direction.

## Challenge and proof connection

A direct text comparison found that the complete model prefix in `Challenge.lean` is identical to `Schur/Model.lean`. Challenge adds the deliberate `main_result : MainTheorem` statement hole. It imports Mathlib alone, and canonical proof-source inspection found no import of Challenge.

`Solution.lean:9` proves exactly `SchurFormal.MainTheorem`. It supplies the concrete `MainVM.mainProgram`, the work and word functions, the closed `MainProof.main_encoded_guarantees` certificate, and the two proved growth estimates to `encoded_main_guarantees_imply_main`.

`Schur/MainGuarantees.lean:13` has no free accuracy, success-probability or trace-provider hypothesis. Its body supplies actual every-path execution bounds, halting, packet fit and the cumulative request-charge bound before invoking the source-to-execution probability theorem. The assembly in `Schur/MainTheoremAssembly.lean` retains the single program and universal constant before all inputs. The existence of the certificate is proved rather than assumed.

A source scan of canonical `Schur/*.lean` and `Solution.lean` found no `sorry`, `admit`, custom `axiom` declaration, `native_decide`, `implemented_by`, `skipKernel` or `trustLevel`. The deliberate Challenge hole is not a proof dependency.

## Scope distinctions

The operational arithmetic permits unrestricted binary exponents and resolves half ties upward. These choices meet the paper's relative-error and sufficient-exponent-range conventions. The result does not certify finite-exponent hardware, overflow or underflow behaviour, exponent-storage bounds, ties-to-even equivalence or bit complexity.

There is no end-to-end refinement theorem for the Python or compiled numerical implementation. Their source code, experimental outputs and floating-point bit patterns are outside this formal result.

The formal gap estimate uses coefficient **2304**, while the manuscript displays the sharper intermediate **576** at `main.tex:375,474,661`. Under the unchanged schedule, `Schur/DetectorBudget.lean` proves a complete failure bound at most `31*p/32 < p`. This replaces the paper's intermediate `5*p/8` ledger at line 668 for the formal route. It preserves the main theorem's `1-p` conclusion and parameter schedule. Neither the sharper intermediate coefficient nor every other manuscript estimate should be described as formalised.

## Actual checking status

Updated on **21 November 2026**, after directly reading the completed submission logs. The full submission build, exact main-theorem axiom audit and Lean Comparator check have now passed. Both the pinned NanoDa checker and Lean's default kernel accepted the complete exported Solution, and Comparator reported `Your solution is okay!`. The completed command exited zero. The transferred-source comparison reported no changed input files during checking.

The current evidence is retained in:

- `verification/full-submission-check.log`, including the completed command, exit-zero result and unchanged-input receipt.
- `verification/full-main-comparator.log`, including full Solution export, NanoDa acceptance, Lean default-kernel acceptance and Comparator success against the separately stated Challenge.
- `verification/full-main-axioms.log` and `verification/full-main-axiom-policy.log`, showing that `SchurFormal.main_result` uses exactly `propext`, `Classical.choice` and `Quot.sound`.
- `verification/checker-versions.log`, `verification/checker-configuration.json` and `verification/check-result.json`, identifying the pinned toolchain, actual configuration and result scope.

The successful run used NanoDa 0.4.17 from the pinned Lean 4.35.0-rc3 toolchain, with 32 checking workers. The adapter changed scheduling only and retained the exported proof, axiom allowlist and checking rules. The submitted 1436 proof files remained identical to the original packaged development sources. In particular, the additional work-only normalisation proposals investigated while the check ran were never promoted to the submission.

Earlier incomplete attempts remain historical evidence. The first development comparison exhausted ConRon's reduction fuel at the old `main_suffix_heap_address` proof. That address proof was replaced by a closed abstract-address proof of the identical statement before this submission was packaged, and its focused verified ConRon check passed. A later full rerun was initially deferred at the user's request, then completion of the submission checks was explicitly authorised. Neither the earlier failed attempt nor the temporary deferral describes the current full Comparator result.

The supplemental older bundled ConRon check of the same complete export reached its reduction-fuel limit at `main_sweep_private_suffix_outside`. `verification/supplemental-bundled-conron.log` records that capacity decline. It is not a successful full ConRon check and does not replace the successful full Comparator run with NanoDa and Lean's default kernel. No proposed proof change was needed for those successful checks.

This establishes the exact formal theorem and the completed local checking result described above. It does not assert Palomar production replay, registry registration, editorial acceptance or independent human mathematical certification. The mathematical scope distinctions in this review remain unchanged.
