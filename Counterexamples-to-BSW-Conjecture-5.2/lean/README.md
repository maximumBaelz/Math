# Counterexamples to a structural rank conjecture for p-adic abelian logarithms

Minfeng Wu · The Hong Kong Polytechnic University · 16 December 2026

## Scope of verification

This is a partial formalization of the article. The project proves the dyadic limit calculation and rank formulas directly. The paper identifies those limits with the classical logarithm. The Jacobian application uses explicit analytic and geometric hypotheses. The [proof map](PROOF_MAP.md) records how the paper supplies them, with references to the Lean declarations.

## Checking the project

The toolchain is Lean 4.33.1. The Lake manifest pins Mathlib to [0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) and records the transitive Git revisions. All source files are UTF-8. From the repository root, change into this directory with `cd lean` before running the commands below. The first command retrieves compiled dependencies. A first build on a new machine needs Git, Lean with Lake and access to the dependencies.

```text
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose OrbitRanks DyadicCurve Products Logarithms Transversal Evaluation PointOrbits BasisChange
```

The project library has eight roots. Lake treats warnings in this library as errors. The audit imports all eight modules through their top-level dependencies. The last command replays the declarations of these modules with the Lean kernel checker. No project-specific Lake option, local path, Python package or external theorem prover is needed for the proofs.

For an automated check after obtaining the dependencies, run `python verify.py` with Python 3.9 or later. It runs the last three commands and checks the declaration names, the axiom lists and the modules replayed. The optional command `python verify.py --recorded` checks the included transcripts without running Lean. This second mode is only a consistency check. The transcripts in [verification](verification) were produced with the pinned Lean and Mathlib on Windows, using the local dependency cache and a fresh build of the project sources.

## Reading the results

Start with [DyadicCurve.lean](DyadicCurve.lean) at `function_field_counterexample`. Its statement is closed. The points are elements of an actual Weierstrass curve group over the algebraic numbers. The values are characterized by convergent sequences over the completed 2-adic field, with limits in the algebraic closure of the local field. The function-field rank is computed over the fraction field of a polynomial ring over the rationals.

[Logarithms.lean](Logarithms.lean) at `product_logarithms` packages the same argument using a partial function defined by that limit. The pointwise convergence proofs are part of the result. For every choice of distinct columns, the ordinary rank counts occupied pairs and the generic rank counts columns. The final clause proves agreement at these points with any additive logarithm having the stated local normalization. This clause does not assume a logarithm in order to construct the matrix or establish its ranks.

[PointOrbits.lean](PointOrbits.lean) proves the general orbit statements from a specified eigenvalue action and the hyperplane consequence of the analytic subgroup theorem. [BasisChange.lean](BasisChange.lean) proves the change-of-basis and interval results, including the construction of a high-degree algebraic scalar.

The [proof map](PROOF_MAP.md) identifies the theorem names, the exact hypotheses and the external arithmetic inputs. The article distinguishes rational structural rank from the variant using algebraic coefficients. In `structuralRank H M`, the parameter `H` controls the witness field. The constraints are always rational.

## Verification record

The audit covers 117 public theorems and lemmas. The only axioms appearing in the output are `propext`, `Classical.choice` and `Quot.sound`. The library declares no additional axioms and contains no incomplete proofs. A theorem with explicit hypotheses can have this same axiom list. Its hypotheses must still be checked in any application.
