# Verification and reproduction

[Paper](pdf/Brumer-Kramer-Paramodular-Conjecture.pdf) · [Source](main.tex) · [Lean transcript](checks/lean.txt) · [Arithmetic transcript](checks/example.txt) · [SHA-256 manifest](SHA256SUMS)

## Scope

The result in §3 is an explicit example of the [Boxer–Calegari–Gee–Pilloni construction](https://arxiv.org/pdf/1812.09269#page=276). Theorem A uses established results independently of `gln`. Theorem B uses the two propositions proved in §4 from the pinned `gln` results and the classical transfer established in §5. The following checks cover parts of the arguments. They do not certify the entire paper.

| File | Checked statement | Boundary |
| --- | --- | --- |
| [BKQuaternion](lean/BKQuaternion.lean) | A concrete tower over the rationals using 5 and 41 is Galois with group isomorphic to the quaternion group of order eight. | The arithmetic of inertia and the geometric twist are proved on paper. |
| [BKPairing](lean/BKPairing.lean) | Decomposition of alternating forms on two copies, the dimension calculation, and nondegeneracy and sign consequences. | Inputs include the polarization, fixed-space dimension and, where needed, the Schur bound. |
| [BKCorner](lean/BKCorner.lean) | Trace identities, anticommutation and linear independence in the split two-by-two calculation of §7. | The central simple algebra descent and Faltings comparison are on paper. |
| [BKRank](lean/BKRank.lean) | Rational center, index one or two, dimension, compatible uniqueness, dual Satake system, all-place local data and arithmetic converse in the challenge language. | Assumes the imported correspondence and comparison clauses. |
| [BKInfinity](lean/BKInfinity.lean) | Both infinitesimal multiplicities equal two and the associated parameter family has the two specified weight-space dimensions. | Uses the archimedean dictionary including `Results.words`. |
| [BKExterior](lean/BKExterior.lean) | Duality of the pairing and the normalized exterior-square pole predicate for a matching rank-four family. | The matrix identity is standalone. The lift criterion uses the challenge. |
| [BKArithmetic](lean/BKArithmetic.lean) | `BKRank.from_form` and `BKRank.from_variety` combine the rank, local data, infinity and exterior statements for the same pair. | The input form is a GL(4) system. The classical transfer from or to a paramodular line is not formalized here. |
| [BKAudit](lean/BKAudit.lean) | Traces direct placeholder carriers in the dependency closure of 19 selected declarations and checks their originating module. | Treats standard libraries as dependencies. This is a diagnostic, not an independent kernel. |

The companion does not formalize the spin Galois representation theorem, the isogeny theorem, Rosati positivity, the proof of ramification and reduction types, the construction of the twisted abelian variety, packet classification, descent of Hecke rationality, or the effective global search. The comparison of the underlying mathematical objects and the analytic normalizations in §4 is a written argument. It remains open to independent review.

## Exact example

From this directory, with Python 3 and assertions enabled, run

```sh
python checks/verify_example.py
```

The script uses rational arithmetic in a biquadratic basis. It checks the two norms, lift identities, congruence modulo four, change of generator, quaternion actions, elliptic invariants and conductor arithmetic. The three inertia-fixed dimensions are inputs from §3. No database queries or floating-point comparisons are involved.

## Which argument uses which upstream statements?

The [comparison log](https://math.mit.edu/~drew/gln/record/check-gln/Results-con-leche-compare/log) records `Results.words`, `Results.functoriality_all_representations` and `Results.weights_zero_one_iff_abelian_varieties`. All three statements agree with the declarations in [Results/Main.lean](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean) at the pinned revision.

The written proof uses [Existence](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L24819-L24826) for the arithmetic twist and identifies the resulting representation by Chebotarev and semisimplicity. It then uses [AlgebraicLifts](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L24688-L24692) and [Squares](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L25238-L25246) to test for a trivial constituent. The Lean companion uses the separate [family formulation](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L32764-L32783). The new argument relating a trivial summand to the analytic pole has not been formalized here.

## Lean runs

Use Lean and mathlib **v4.34.1**, and Python 3.10 or later. Run the commands below from a built mathlib project using its Lake environment. Replace the example paths with local absolute paths. The driver compiles the project files into a new temporary directory and removes that directory on exit.

For the three standalone modules, no upstream file is needed.

```sh
lake env python /path/to/Brumer-Kramer-Paramodular-Conjecture/checks/check_lean.py
```

For all eight modules, download [Challenge.lean at the pinned revision](https://github.com/constantterm/gln/raw/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean) as `Challenge.lean`. Keep the original bytes. The driver checks its SHA-256 fingerprint before using it.

```sh
lake env python /path/to/Brumer-Kramer-Paramodular-Conjecture/checks/check_lean.py /path/to/Challenge.lean
```

The recorded [run](checks/lean.txt) used Python 3.10.12, Lean 4.34.1 on Windows and a local mathlib environment configured for that toolchain. It used the additional `--use-olean` flag with a prebuilt `Challenge.olean` beside the pinned source. This flag trusts that cache. The default two-path command rebuilds the statement interface from source. Neither command builds the upstream proof repository. The transcript records both interface digests. The cached binary hash can differ across builds.

### How to read the axiom output

- The reported standalone theorems use subsets of `propext`, `Classical.choice`, and `Quot.sound`. The dual pairing identity in `BKExterior` also has this property.
- The imported [challenge](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean) contains placeholders, including declarations used by types. Its source SHA-256 is `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`. The integrated theorems report `sorryAx`. No project proof introduces a local placeholder.
- In the recorded audit the parameterized theorems `rank_four`, `reverse_rank`, `balanced`, `family_of_type_four`, `exterior_iff_of_lifts` and `exterior_iff_of_belongs` add zero placeholder carriers beyond those in their types. Each integrated theorem reaches 38 carriers through its type and 123 further carriers through its body, all within `Challenge`. Counts are counts of declarations referring to placeholders, not counts of independent mathematical conjectures.
- The [pinned upstream implementation](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) and its comparator file serve different purposes. [Andrew Sutherland’s independent report](https://math.mit.edu/~drew/gln/) at 15:24 UTC on 30 December 2026 recorded six passes and two checks with no verdict. It explains what was checked and the comparator settings. It does not verify this manuscript or the classical interpretation of the definitions.

## Manuscript

Run pdfLaTeX twice from this directory, or until the references stabilize. The bibliography is included in the source. The build used TeX Live 2024 with the New TX fonts.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The [manifest](SHA256SUMS) covers all other published files in this directory, including the distribution PDF. A fresh typeset copy may differ bytewise because of timestamps and TeX versions. To compare the published files on a system with GNU coreutils, use `sha256sum -c SHA256SUMS` before rebuilding. Check out the sources without line-ending conversion when verifying file hashes.
