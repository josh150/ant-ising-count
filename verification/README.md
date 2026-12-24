# Verification evidence

All checks were made on 24 December 2026 with Lean 4.37.0 and the pinned Mathlib. They were made before the first commit here, on a test version with the same Lean files, Comparator configuration, Lake files and toolchain pin. [replay.log](replay.log) gives the SHA-256 of every Lean file tested, to compare with [SHA256SUMS](../SHA256SUMS).

## Replay

[replay.log](replay.log) is the end of a run of `replay.sh` in a fresh copy, with compiled copies of the pinned dependencies already in place. The fifteen theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` rechecked all nine proof modules. No proof source contains `sorry`, a new axiom, `native_decide` or an unchecked execution primitive.

Two Python models, written apart from the Lean, agree with the Lean definitions on five runs and six full counts of states. They also check the laws in exact fractions on small graphs and tori. On the 2 × 4 torus with RLL and the 2 × 2 torus with RRRLL, the two sides of the test agree on every cycle, and no single cycle passes it.

## Challenge alone

[canonical-challenge.log](canonical-challenge.log) is the output of `scripts/check-challenge.sh`. It compiles Challenge.lean with only Lean core and the pinned dependencies on the search path. The fifteen warnings are the intentional placeholders. The Challenge repeats Model.lean and the fifteen proved statements, byte for byte.

## Sandboxed Comparator

[comparator.log](comparator.log) is a run of `lake comparator --config comparator.json --paranoid` in a virtual machine with Linux aarch64, Bubblewrap 0.12.0 and Lean 4.37.0, which compiled everything from source, Mathlib included. All six kernels accepted the solution for the fifteen targets: Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default. A script confirmed the commit, toolchain, targets and verdicts from the log. The commit it names, `bbd1537`, is the test version described above and is not in this repository's history. The copy here leaves out only the virtual machine's startup messages.

## Metadata

`scripts/metadata.sh` accepts formalization.yaml, the Lean sources, the license file and the workflow, using [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission) at `caa497978142027688f3644be6a876fc0a797180` ([metadata.log](metadata.log)).

## Review

A Claude session that had not worked on the package compared the fifteen statements with the README, PROOF.md and the metadata, checked the credit to earlier work, and tested the laws and the test with programs of its own. It found no error in the theorems. The repairs it required to the text were made, and a second such session checked them. After that, the four directions in Model.lean were listed by hand instead of by Lean's `deriving`, because the automatic version made Comparator report a difference in names. No theorem or statement changed.

## Not done

- Review of the mathematics by a person.
- Palomar's hosted checks. Nothing has been submitted to Palomar.
