# Submission package review

This preparation review predates the completed full check. Its final result
and separate evidence audit are in `final-comparator-evidence.md`.

This is an AI review by the packaging agent. I authored the static package
checker, so its implementation review is not independent of its author. I did
not author the copied mathematical proofs. The mathematical statement review
and current Palomar policy review were assigned separately.

The inspected package has one pinned Lake project, a separate Mathlib-only
Challenge, and Solution's complete recursive local proof closure. The closure
contains 1,436 modules including Solution. Its imported nonlocal source roots
are Init and Mathlib. The Challenge definitions match Model, followed by one
deliberate comparison hole. Solution's local closure contains no explicit
proof hole, custom axiom or native-execution trust construct found by the
comment-aware source scan.

The actual static checks passed on the inspected source tree. They
checked ordinary source files, module headers and source limits, complete
imports, plain Comparator settings, exactly the three permitted axioms,
pinned GitHub dependency revisions, the resolved Mathlib toolchain, metadata
structure and source-origin profile, and the matching
Apache-2.0 licence. Challenge is 310 lines and 14,005 bytes. The ten lines
above the preferred surface are advisory, while both hard size limits pass.
The final generated report is `verification/package-check.json`.

The checker also rejects duplicate JSON keys and requires every inventory entry and local metadata source to
exist. The registered module paths and byte counts must match the complete
Solution closure. This is a structural consistency check. It does not compare
the package with the development tree. The root preparation agent separately
checks the copied proof bytes against that tree.

The actual reproduction scripts contain no development host dependency. The
packaged Comparator wrapper preserves the plain submission configuration and
uses the pinned Lean and NanoDa tools. Bundled ConRon is an explicit optional
local check. The earlier custom thread-count wrapper is excluded. Palomar
applies its own protected verifier, so local script preparation is distinct
from passing that verifier.

The prepared workflow is manual, with read-only repository permissions and
pinned actions. It neither runs on package creation nor publishes anything.
The root agent added explicit pipeline failure handling to the theorem-build
step after review. A future workflow can build the proof and optionally run
the full comparison. No workflow success is asserted here.

README, PROOF, SUBMISSION, metadata and the evidence index consistently state
that the full-main Comparator rerun remains deferred. They distinguish the
earlier successful full Lean/axiom check from the later focused address-proof
repair and its successful verified ConRon check. The inspected package does
not claim a successful full NanoDa comparison, Palomar mechanical acceptance
or independent human certification. No new full proof build or comparison
was run in this packaging review.

The known arithmetic and fidelity limits are stated: unrestricted binary
exponents, upward half ties, unit-operation complexity, no numerical-software
refinement, and the independently proved Gaussian coefficient 2304 with the
unchanged schedule's failure bound `31*p/32`. These do not reduce the main
theorem's requested `1-p` conclusion. Formal mathematical fidelity is assessed
in `main-theorem-fidelity.md`, rather than inferred from package structure.
