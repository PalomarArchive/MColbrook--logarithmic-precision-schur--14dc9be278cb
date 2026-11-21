# Final Comparator evidence review

Reviewed on 21 November 2026 by the Codex packaging agent. This is an AI
evidence review, not independent human certification. I authored the static
package checker and reviewed the optional scheduling adapter. I did not edit
the submitted mathematical proof files or launch another checking job for
this review.

I independently inspected the completed `full-submission-run.log`,
`main-comparator.log`, `main-axioms.log` and `main-axiom-policy.log`. The retained
copies are identified in `verification/README.md`. This review checks the
actual completed output, rather than inferring success from a running process
or from earlier component checks.

## Result

The full submission check passed. The evidence contains all of the following:

- The pinned Lean version is `4.35.0-rc3`, commit
  `470d5ce1400764999581fd26d5d72b00d990b0f4`.
- The axiom query identifies `SchurFormal.main_result : SchurFormal.MainTheorem`.
  Its one complete transitive report contains exactly `propext`,
  `Classical.choice` and `Quot.sound`, and the named policy check passes.
- Comparator exports `SchurFormal.main_result` from both the independent
  Challenge and Solution environments. The submission configuration names
  that theorem, supplies no definition holes and permits only those three axioms.
- The completed comparison reports that NanoDa accepts the solution and that
  Lean's default kernel accepts the solution, followed by
  `Your solution is okay!`.
- The enclosing command returns exit code zero after 4637.8 seconds. Its
  final result is `FULL SUBMISSION CHECK RESULT: PASS`.
- The run reports no transferred source files changed during checking.

I also compared all 1,436 registered proof files directly with the original
development files. The differences list is empty. The additional proposed
base-address and private-suffix proof repairs remain outside the submitted
proof closure and were not promoted. The accepted result therefore covers
the unchanged submitted proof, rather than a later untested replacement.

## Checker configuration

The actual logged NanoDa configuration uses 32 workers, precisely the three
permitted axioms, the standard Nat and String extensions, and the pinned
integrated Comparator's false unexpected-axiom flag. The reviewed adapter
changes only the worker count and executes the same pinned NanoDa binary.
This is a local scheduling override, not a claim to have run Palomar's exact
four-worker production invocation.

The false flag does not admit additional axioms. The installed NanoDa help
explains that an unpermitted axiom is omitted from its environment and a later
attempt to use it fails. Comparator separately checks the theorem's axiom
closure, and the actual full-main report permits only the stated three.
The compiler-trust axiom appearing in an example help configuration is absent
from this run's allowlist.

## Separate checks and limits

A supplemental bundled ConRon attempt exhausted reduction fuel at
`main_sweep_private_suffix_outside` and exited with code 3. That output is
retained as a separate resource-limit result. It is not a ConRon PASS and is
not silently folded into the successful Lean/NanoDa comparison.

The independent mathematical statement comparison is in
`reviews/main-theorem-fidelity.md`. This evidence audit does not rederive every
lower lemma or extend the formalisation's stated arithmetic and software
scope. It establishes the successful full local Comparator check for the
specified theorem and unchanged proof sources. It does not establish Palomar
registration, editorial acceptance or independent human review.
