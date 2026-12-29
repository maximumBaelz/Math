# Verification report

[Reproduce the checks](lean/README.md) · [Proof map](lean/PROOF_MAP.md) · [File checksums](SHA256SUMS)

The two mathematical inputs have separate verification records. **The local build of the combined target `Main` was paused before completion.** This release contains no successful end-to-end build record for the two closed theorems.

| Check | Recorded result |
| --- | --- |
| Lean | [4.34.1](lean/lean-toolchain) |
| Mathlib | [d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) |
| [Local build](lean/verification/reduction.log) | All 13 modules of `ALWZ` passed with warnings treated as errors |
| [Axiom reports](lean/ALWZ.lean) | Nine declarations use only `propext`, `Classical.choice` and `Quot.sound` |
| [Kernel replay](lean/verification/replay.log) | All 13 local modules passed |
| [Fresh replay](lean/verification/fresh.log) | `leanchecker --fresh ALWZ` passed |
| [Statement and dependency audit](lean/verification/formulas.log) | Both expanded probability formulas and five dependency checks passed |
| [External build record](https://github.com/isitsolved/lean-receipts/blob/c3c86377ff82b2ec0511cbc7e5803d05c7c28360/receipts/06c1289c06c9-openai-math-erdosradosunflower/receipt.json) | `ACCEPTED` for OpenAI's `erdosRadoSunflower` at `3344da5` |
| [Source comparison](lean/verification/upstream.json) | 7,314 source files matched after reversing the official compatibility patches |
| Manuscript | Four A4 pages in each of the English and Chinese editions |

## What the local checks establish

[PaperAudit.lean](lean/verification/PaperAudit.lean) expands the events, quantifiers and probability denominators independently. Lean checks that these propositions agree by definition with `Conjecture51` and `Conjecture52`. The audit also inspects specified direct references in proof terms and their transitive axiom sets.

The theorem `both_of_exact` takes `ExactThree` as an explicit hypothesis. The two equivalences `iff51` and `iff52` require no such hypothesis. The axiom reports concern the dependencies of the proofs. They do not discharge an explicit hypothesis.

## How the external theorem enters

The independent [receipt](lean/verification/receipt.json) names [FixedBase.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean) as its target. [Interface.lean](lean/ALWZ/Interface.lean) compares the transcribed statement from the receipt with the source declaration by definitional equality. Its theorem `via_upstream` specializes that statement to three petals.

[Main.lean](lean/Main.lean) imports the actual proof and applies `via_upstream`. A full local check still requires `lake build Main`, the [final audit](lean/verification/Final.lean) and the replay of `Main`. The external receipt concerns only the classical input. The source comparison checks file identity and imports. Neither check runs the application in `Main`.
