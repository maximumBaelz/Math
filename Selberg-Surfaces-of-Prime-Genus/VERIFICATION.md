# Verification report

[Reproduce the checks](lean/README.md) · [Proof map](lean/PROOF_MAP.md) · [Published file checksums](SHA256SUMS)

| Check | Recorded result |
| --- | --- |
| Lean | 4.34.1, compiler commit `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib | v4.34.1, prebuilt |
| Compilation | 192 proof modules and the audit program passed with warnings treated as errors |
| Axiom audit | 2,193 theorem declarations, including generated declarations |
| Kernel replay | All 192 local proof modules passed |
| Manuscript | Six A4 pages, with source in [main.tex](main.tex) |

## What was checked

[Audit.lean](lean/Audit.lean) imports all proof modules, rejects locally declared axioms and checks theorem dependencies using `Lean.collectAxioms`. The allowed logical axioms are `propext`, `Classical.choice` and `Quot.sound`. The source scan of the 192 modules and the audit file found no proof placeholders. The main theorems take [explicit mathematical hypotheses](lean/PROOF_MAP.md), including projected Maass statements and classical results. The audit does not prove those hypotheses.

## Separate check of the arithmetic input

The [independent comparison log](https://math.mit.edu/~drew/gln/record/check-gln/Results-con-leche-compare/log) identifies `Results.eigenvalue_one_quarter_implies_artin` as justified by the upstream solution. The [published challenge](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37647-L37648) states this result as a conjunction of eight propositions.

- [SelbergLink.lean](lean/statement-check/SelbergLink.lean) proves 12 implications and equivalences using the relevant definitions. All 12 passed the standard three-axiom check.
- [StatementCheck.lean](lean/statement-check/StatementCheck.lean) compares the complete type and checks the projection from a variable of that type. The challenge deliberately contains proof placeholders in definitions. The [comparison log](lean/statement-check/verification.log) reports `sorryAx` for the full type and its projection. This comparison cannot supply the upstream proof.
- Both new modules passed kernel replay. [Reproduction instructions](lean/statement-check/README.md) describe the separate check. The upstream solution was not rebuilt locally.

## Reading the records

- The [final log](lean/verification/verification.log) shows the theorem signatures, axioms and final status. The [build records](lean/verification/verification.json) give the checked source and object hashes and the dependency identifiers.
- The kernel checks ran in batches. The [replay index](lean/verification/checks/replay-index.tsv) connects each final module to the last log recording its replay. The [earlier logs](lean/verification/checks/) reflect the source sets at those stages. The last incremental run reused 191 verified objects and replayed the updated main entry point. Its elapsed time covers that run only.
- Machine-specific working directories in the logs were shortened to `tmp/proof-check`. The public runner accepts explicit tool paths. The hashes of all 193 Lean source files match the original verification records.
- To verify the published files on a system with GNU coreutils, run `sha256sum -c SHA256SUMS` in this project directory. The manifest covers all published project files except itself.
