# Eichler–Shimura over number fields and the quaternionic case

**Minfeng Wu** · Research draft · 30 December 2026

[Read the paper](pdf/Eichler-Shimura-Number-Fields.pdf) · [LaTeX source](main.tex)

The paper studies weight-two cuspidal representations of GL(2) over number fields. Theorem 1 deduces the abelian variety alternatives from the correspondence in [gln at revision 2e2c0bfdd88e](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). It identifies the coefficient field, conductor and finite Euler factors. Theorem 3 gives a separate local argument for quaternionic multiplication under its stated hypotheses. Sections 7 and 8 treat Taylor's formulation in ordinary cohomology.

## Verification status

The manuscript presents proposed proofs for mathematical review. Its arithmetic deduction uses the stated gln correspondence. The local Lean checks use the upstream statement export, which contains proof placeholders. The general comparison on a common special fibre and the geometric comparison for Taylor's cohomology formulation still require inputs in the Lean development.

## Building the paper

Run `pdflatex main.tex` three times with the newtx, microtype, hyperref and bookmark packages installed. The bibliography is included in the source.

OpenAI Codex assisted with the arguments, literature checks, formalization and drafting.
