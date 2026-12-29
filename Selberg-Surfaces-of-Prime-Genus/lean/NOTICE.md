# Source attribution

Parts of `InterfaceCore.lean` adapt definitions from [constantterm/gln, Challenge.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean) at commit `9924a353b78b2920c20fdf585ae0e302d6206451`. Those portions are under the [Apache License, Version 2.0](LICENSE-Apache-2.0.txt). The file records the corresponding lines of the upstream source.

The local version changes the enclosing namespaces, keeps only the required predicates and clauses, and treats the selected statements as hypotheses. No upstream proof object or upstream build is included. The code does not check that the local propositions are definitionally identical to those in an installed copy of that project.

Lean and Mathlib are separate prerequisites and are not distributed in this archive. The paper gives bibliographic references for the classical mathematical inputs.
