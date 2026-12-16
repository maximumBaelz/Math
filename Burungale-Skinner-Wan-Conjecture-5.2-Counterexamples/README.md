# Counterexamples to a structural rank conjecture for p-adic abelian logarithms

Minfeng Wu · The Hong Kong Polytechnic University · 16 December 2026

- [Read the article](pdf/Structural-Rank-Minfeng-Wu.pdf)
- [LaTeX source](main.tex)
- [Formal proofs and build instructions](lean/README.md)
- [Correspondence between the paper and Lean](lean/PROOF_MAP.md)
- [Kernel replay](lean/verification/kernel.txt) and [axiom audit](lean/verification/axioms.txt)

The paper gives counterexamples to [Burungale, Skinner and Wan, Conjecture 5.2](https://arxiv.org/abs/2603.20886) with rational structural rank. Two independent points on the square of an elliptic curve give a 2-adic logarithm matrix of rank one and rational structural rank two. The paper also gives a family of absolutely simple Jacobians for which the rank gap persists in every algebraic basis of invariant differentials. The examples have extra endomorphisms.

## Reading guide

| Pages | Result |
| --- | --- |
| 1–2 | The conjecture, the two-column counterexample and the criteria in Theorems 1.1 and 1.2 |
| 3–5 | How to compute structural rank and prove the product formula by doubling |
| 5–8 | How conjugate roots determine the structural rank and tangent eigenvalues determine the ordinary rank |
| 9 | Two selections of four points on the same Jacobian with different ordinary ranks |
| 10–11 | Changes of differential basis and the criterion for equality in every basis |
| 11–12 | Scope of the formalization, mathematical inputs, use of AI and references |

## Reproducing the results

Run the commands below from the repository root. The Lean project lives in [lean/](lean/). Its toolchain file selects Lean 4.33.1 and its Lake manifest pins Mathlib and the other dependencies.

### Build and check the Lean proofs

With Git, Lean with Lake and Python 3.9 or later installed, run the following commands. The first run downloads dependencies and their compiled cache.

```sh
cd lean
lake exe cache get
python verify.py
```

The script builds the eight modules, checks the axiom report for 117 declarations and runs the Lean kernel checker. For the individual commands and a guide to the source files, see [the Lean instructions](lean/README.md).

### Check the saved verification records

From the repository root, the following command checks the Lean file digests and recorded transcripts using only the Python standard library. It does not run Lean.

```sh
python lean/verify.py --recorded
```

### Rebuild the PDF

The source is self-contained, with an inline bibliography. Run pdfLaTeX twice from the repository root. The first pass creates the cross-reference file. The second resolves the links.

```text
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

The build creates `main.pdf`. The tracked [article](pdf/Structural-Rank-Minfeng-Wu.pdf) is the typeset version. No external figures, bibliography database or shell escape are needed.

## File integrity

The root `SHA256SUMS` lists every distributed file except the manifest itself. On systems with GNU Coreutils, run `sha256sum -c SHA256SUMS` from the repository root to verify the complete set. The file `lean/SHA256SUMS` covers the Lean project separately.

## Scope of the Lean formalization

The article includes a **partial Lean 4 formalization**. Section 8 on pages 11 and 12 identifies the precise statements checked by Lean and the arguments used to apply them.

- **Theorem 1.1.** Lean establishes point independence, convergence of the doubling limits, the rank formulas and the product criterion. It proves agreement on the selected points with every normalized additive logarithm. Section 3 invokes the classical construction and normalization of the elliptic logarithm to identify the limit matrix with the matrix in Conjecture 5.2.
- **Theorems 1.2 and 5.1.** The Lean results assume the hyperplane implication (13) and the action on logarithm coordinates. Sections 5 and 6 derive these inputs from the analytic subgroup theorem, simplicity and the calculation on differentials.
- **Theorem 7.1 and Corollary 7.2.** Lean proves the matrix results and the implication from a torsion kernel to rational column independence. Section 7 establishes the kernel condition for the abelian logarithm.

See the [verification report](VERIFICATION.md) and the [theorem-by-theorem proof map](lean/PROOF_MAP.md) for details.
