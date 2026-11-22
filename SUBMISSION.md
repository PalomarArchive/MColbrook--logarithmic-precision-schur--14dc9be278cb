# Palomar submission preparation

Requirements were checked against the official submission standard on
20 November 2026. The root of this folder is the intended repository and Lean
project. The chosen repository licence is Apache-2.0.

## Checks possible before upload

| Requirement | Package preparation |
| --- | --- |
| One Lakefile, toolchain and exact dependency manifest | Root TOML project, Lean `v4.35.0-rc3`, exact Mathlib and dependency revisions. |
| Supported Lean and matching Mathlib toolchain | rc3 exceeds the current rc2 minimum and matches the resolved Mathlib revision. |
| Readable independent Challenge | Mathlib-only imports, one deliberate theorem hole, identical model definitions to `Schur/Model.lean`. |
| Closed Solution and plain Comparator configuration | `SchurFormal.main_result`, no missing definitions, only the three permitted axioms. |
| Every submitted Lean source uses `module` and is at most 10,000 lines | Checked over the complete package, including the axiom-query module. |
| Challenge at most 1,000 lines and 100 KiB | 310 lines and 14,005 bytes. It exceeds the preferred 300-line surface by ten lines, which is an advisory warning. |
| No Lean symlinks, submodules, LFS pointers or compiled artifacts | Only ordinary source files and selected text evidence are included. |
| Checkout below 500 MiB | Complete source package is well below the limit. See the generated static report for its measured size. |
| Licence and metadata agree | Exactly one root `LICENSE`, with the official Apache-2.0 text and matching SPDX value. |
| Metadata, provenance and review disclosure | `formalization.yaml` uses the JSON subset of YAML, v0.4. Source types and relationships follow Palomar's current vocabulary. |
| Paper statement fidelity | Fresh AI review confirms the full main theorem, with precise scope qualifications. |

`scripts/check-package.py` checks these local structural conditions and the
proof closure. `scripts/verify-metadata.py` additionally validates the metadata
against the retained official v0.4 schema when Python's `jsonschema` package is
available. These local checks do not run Palomar's own verifier or its licence
detector.

The toolchain at the resolved Mathlib revision was read directly from its
canonical public source and retained as `sources/mathlib-lean-toolchain`.
The packaged metadata validator passed locally, as shown in
`verification/metadata-schema.log`. The first package compared all 1,436
files in Solution's local proof closure with the development sources.
`verification/source-inventory.json` identifies the proofs revised for resubmission.

## Completed local verification and submission steps

The resubmission uses a one-step branch lemma for the main program's two
formation outcomes and an induction for the dot-product program counter.
The [verification record](verification/check-result.json) identifies the
checked proof and records the full build, main-theorem axiom audit, Comparator
output and memory use with the pinned default of four NanoDa workers.

Palomar's production verifier rebuilds the submitted public commit with its
own protected configuration and pinned tools. Current production requires Lean
and NanoDa, then separately attempts an updated ConRon replay. The optional
local bundled ConRon check is not that production replay. No current Palomar
production mechanical or editorial acceptance is claimed here. The completed
local checks are documented separately from Palomar's own verification.

On the [submission form](https://submit.palomar-registry.org/), enter
`MColbrook/logarithmic-precision-schur`, the full 40-character SHA of the
public commit, and `comparator.json`. Leave the project directory and metadata
path blank to use the root project and its `formalization.yaml`. Leave the
existing Palomar ID blank when retrying the unsuccessful submission. Matthew
J. Colbrook is the responsible author and maintainer named in the metadata. After signing in
with GitHub and submitting, save the status link to review Palomar's results
and decide whether to register.

## Official sources

- [Submission instructions](https://palomar-registry.org/how-to-submit)
- [Binding submission standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
- [Minimum supported Lean](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/toolchains.json)
- [Current checker pins](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/checker-revisions.json)
- [Metadata profile](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/formalization-profile.json)
- [Upstream metadata standard](https://github.com/mathlib-initiative/formalization.yaml)

Policy can change. The final public snapshot will be checked against the policy
in force when it is submitted.
