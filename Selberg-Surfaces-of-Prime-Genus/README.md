# Selberg surfaces of prime genus and a quantitative bound for filling modular cusps

Research note · 29 December 2026

[Read the paper](pdf/Selberg-AB.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean/README.md) · [Proof map](lean/PROOF_MAP.md) · [Verification report](VERIFICATION.md)

**Can a closed hyperbolic surface have first positive Laplace eigenvalue at least 1/4 in arbitrarily large genus?** This note gives two conditional constructions for [Hide, Macera and Thomas, Problem 1.3](https://arxiv.org/pdf/2508.14874#page=2).

## Results

**A. Prime genera.** Under the Maass-form inputs S and U on page 2 and the classical inputs on page 6, every prime $p$ occurs as the genus of a closed hyperbolic surface with $\lambda_1>1/4$. A subsequence has both genus and systole tending to infinity. For the weak inequality $\lambda_1\geq 1/4$, the argument only needs the good-prime bound at infinitely many levels $13p$ with trivial character, together with the classical inputs.

**B. Filling cusps.** Let $X_N$ be the compactification of the principal modular surface $Y_N$ for $N\geq 7$. Put $L=L(2,\chi_{-3})$. The ratio of the two hyperbolic metrics gives a comparison factor $m_N$ with

$$
\lambda_1(X_N)\geq m_N\,\lambda_{\mathrm{gap}}(Y_N),
\qquad m_N>1+\frac{45L}{N^2},
\qquad m_N=1+\frac{45L}{N^2}+O(N^{-4}).
$$

The metric estimate is independent of S and U. With S and the stated spectral inputs, it gives $\lambda_1(X_N)>1/4+45L/(4N^2)$. The sharp coefficient concerns the metric comparison factor. The estimate for the eigenvalue is a lower bound.

## Scope of the formal proofs

The [main declarations](lean/SelbergResults.lean) take explicit hypotheses. The project uses local projections of two statements from [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). Its upstream proofs were neither imported nor checked here. The classical inputs include area and genus formulas, spectral transfer and decomposition, and compactification with a disk covering. The [proof map](lean/PROOF_MAP.md) lists the inputs for each result.

The local audit covers 192 proof modules and 2,193 theorem declarations, including generated declarations. The [verification report](VERIFICATION.md) explains how to reproduce the checks.

## Reading guide

| Pages | Topic |
| --- | --- |
| 1–2 | Prime genera, growing systole, and the two Maass-form statements |
| 3 | Compactification and the variational comparison |
| 4–5 | Quantitative lower bound and the matching upper bound for the metric factor |
| 6 | Formal hypotheses and references |

To typeset the article, run `pdflatex main.tex` twice in this directory.
