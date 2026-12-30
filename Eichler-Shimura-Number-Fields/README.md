# Eichler–Shimura over number fields and the quaternionic case

**Minfeng Wu** · Research draft · 30 December 2026

[Read the paper](pdf/Eichler-Shimura-Number-Fields.pdf) · [LaTeX source](main.tex) · [Download the Lean companion](Eichler-Shimura-Lean-v3.zip) · [Browse Lean](lean/README.md) · [Verification report in Chinese](lean/REPORT.md) · [Checksums](SHA256SUMS)

The paper studies weight-two cuspidal representations of GL(2) over number fields. Theorem 1 deduces the abelian variety alternatives from the correspondence in [gln at revision 2e2c0bfdd88e](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). It identifies the coefficient field, conductor and finite Euler factors. Theorem 3 gives a separate local argument for quaternionic multiplication under its stated hypotheses. Sections 7 and 8 treat Taylor's formulation in ordinary cohomology.

## Verification status

The manuscript presents proposed proofs for mathematical review. Its arithmetic deduction uses the stated gln correspondence. The local Lean checks use the upstream statement export, which contains proof placeholders. The general comparison on a common special fibre and the geometric comparison for Taylor's cohomology formulation still require inputs in the Lean development.

## Lean companion

The third edition extends the checks described in Section 9 of the paper. The archive contains the source, the verification scripts, the check logs and a statement-by-statement report. The main arithmetic result is [`NumberFieldES.number_fields`](lean/ESNumberFields.lean). The stronger [`NumberFieldES.arithmetic_and_reduction`](lean/ESArithmeticReduction.lean) takes the cyclic norm and Rosati theorems as explicit inputs.

| Check | Result |
| --- | --- |
| Lean 4.34.1 with the pinned gln statement export | 317 files passed |
| Supplementary checks | 5 files passed |
| Independent Lean and Mathlib run | 91 of the 317 files passed without gln |

The audits found no new local axioms or direct proof placeholders. Of 3,245 theorem declarations, including generated auxiliaries, 666 inherit `sorryAx` through the external statement export. The three optional adapters under `full-gln` require a full gln proof build. They are excluded from the counts. The paper and formalization are open for review.

The [local embedding tests](lean/supplement/ESLocalDegreeOne.lean) and the [global deduction from local Tate data](lean/supplement/ESGlobalOfLocal.lean) are in the supplement. See the [main audit](lean/checks/statement.json), [supplementary audit](lean/checks/supplement.json) and [dependency table](lean/checks/theorems.tsv) for details. The files under `lean/` match the contents of `ESLean/` in the archive byte for byte.

## Building the paper

Run `pdflatex main.tex` three times with the newtx, microtype, hyperref and bookmark packages installed. The bibliography is included in the source.

OpenAI Codex assisted with the arguments, literature checks, formalization and drafting.
