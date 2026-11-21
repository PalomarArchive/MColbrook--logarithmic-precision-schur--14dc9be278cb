# Independent AI review of the address-proof normalization

Reviewed 20 November 2026 by a Codex subagent distinct from the successful
candidate's author. This is an AI source/fidelity review, not human review.
The reviewer authored the earlier unsuccessful reflexivity and match/simp
probes and knew the checker-fuel strategy; that shared context is disclosed.

I read `verification/work/MainSuffixAddressAbstract.lean`, the actual
integrated `Schur/MainSweepHeapResources.lean`, its archived predecessor
`verification/before-address-fuel-repair/MainSweepHeapResources.lean`, and the
definitions of `SuffixData`, `suffixBase`, `SweepData` and `mainSweepData`.
I also inspected the complete before/after file diff.

No statement weakening, additional assumption, or existing data/program/schedule
change was found. `main_suffix_heap_address` retains exactly the original
parameters `n`, `R`, `ss`, `qs`, `i` and original equality conclusion. The seven
cases of `main_suffix_heap_region`, all original imports/options, and all
downstream statements/proofs are unchanged. The changed theorem header differs
only in whitespace.

The added `suffixDataWithAddress` is a proof helper parameterized by an arbitrary
region-to-natural address function. It reproduces every one of the eleven
`SuffixData` fields, including both pointer swaps and `R`. The universally
quantified `suffix_address_abstract` has no premises. The bridge substitutes
the actual `BFSHeap.base n` and proves equality with the existing
`mainSweepData` projection by reflexivity. `congrArg` followed by transitivity
then proves the unchanged target. No injectivity, positivity, resource,
spectral, success or numerical hypothesis is introduced. Existing operational
data still comes from the unchanged `mainSweepData` definition.

The successful work leaf's exact checking record is
`verification/main-suffix-address-abstract-build-2.log`: Lean exit 0, with all
three helper/final reports limited to `propext`, `Classical.choice`, `Quot.sound`.
`verification/work/main-suffix-abstract-conron.log` records pinned export exit 0
and ConRon `--verified --jobs=32` acceptance of 4178 declarations, exit 0, in
4.537 seconds. These checks were performed by another agent; I independently
reviewed their source and actual output. The earlier build-1 failure is
historical and is not acceptance evidence.

I then independently compiled the entire integrated module from
`verification/work/MainSweepHeapResourcesIntegratedReplay.lean`, an exact-byte
copy of the canonical file; `git diff --no-index --quiet` confirmed equality.
The unique work-module replay emitted successfully, Lean exit 0, recorded in
`verification/work/main-sweep-heap-resources-integrated-independent-replay.log`.
All seven named theorem axiom reports (the added helpers, unchanged target and
downstream resource lemmas) independently passed with precisely the three
permitted axioms. Exact report-name coverage and permitted-axiom policy were
checked by `verification/work/check_integrated_address_axioms.py`; output is
retained in the corresponding `...-independent-axioms.log` and
`...-independent-policy.json`. No canonical sources or canonical build outputs
were written by this independent replay.

The integrated helper/proof block matches the successful work candidate.
The complete full-main Comparator rerun remains a separate obligation; this
review does not claim that pending result.
