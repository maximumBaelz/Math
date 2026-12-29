# Attribution

The comparison uses the unmodified Challenge.lean file from [constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean). The instructions in [statement-check](statement-check/README.md) give the download link and the SHA-256 digest. The source is distributed under the [Apache License, Version 2.0](LICENSE-Apache-2.0.txt).

Parts of InterfaceCore.lean adapt definitions from that file, with changed namespaces and only the required fields. SelbergLink.lean introduces a local statement of the good-prime equivalence and proves transfers between the two sets of definitions. StatementCheck.lean repeats the eight-part type for comparison and projects fields from an explicit argument. These are local adaptations. The full formal solution and the Lean and Mathlib toolchains are separate.
