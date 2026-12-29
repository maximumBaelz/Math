# Selberg surfaces of prime genus and a quantitative bound for filling modular cusps

Minfeng Wu · The Hong Kong Polytechnic University · 30 December 2026

[Read the paper](pdf/Selberg-AB.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean/README.md) · [Proof map](lean/PROOF_MAP.md) · [Verification report](VERIFICATION.md)

**Can a closed hyperbolic surface have first positive Laplace eigenvalue at least 1/4 in arbitrarily large genus?** We give two constructions answering [Hide, Macera and Thomas, Problem 1.3](https://arxiv.org/pdf/2508.14874#page=2).

## Results

**A. Prime genera.** We prove that for every prime $p$ there exists a closed hyperbolic surface of genus $p$ with $\lambda_1>1/4$. The proof applies the [Maass-form result of constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L152-L155) to the new spectrum of a quaternionic quotient. See the [short proof](lean/statement-check/Proof.md). A subsequence has both genus and systole tending to infinity. For the weak inequality $\lambda_1\geq 1/4$, the argument only needs the good-prime bound at infinitely many levels $13p$ with trivial character, together with the classical inputs.

**B. Filling cusps.** Let $X_N$ be the compactification of the principal modular surface $Y_N$ for $N\geq 7$. Put $L=L(2,\chi_{-3})$. The ratio of the two hyperbolic metrics gives a comparison factor $m_N$ with

$$
\lambda_1(X_N)\geq m_N\,\lambda_{\mathrm{gap}}(Y_N),
\qquad m_N>1+\frac{45L}{N^2},
\qquad m_N=1+\frac{45L}{N^2}+O(N^{-4}).
$$

The metric estimate is independent of S and U. Applying S and the spectral decomposition gives $\lambda_1(X_N)>1/4+45L/(4N^2)$. The sharp coefficient concerns the metric comparison factor. The estimate for the eigenvalue is a lower bound.

## Scope of the formal proofs

The paper cites the upstream theorem and the classical results listed on page 6. [Andrew V. Sutherland's verification record](https://math.mit.edu/~drew/gln/) covers the upstream formal statements. The [local Lean results](lean/SelbergResults.lean) take the arithmetic and geometric inputs as explicit hypotheses. We have not checked the full argument in a single Lean build.

The original audit covers 192 proof modules and 2,193 theorem declarations. The [additional checks](lean/statement-check/) compare the complete upstream type and audit 12 transfer lemmas. See the [verification report](VERIFICATION.md) for the scope and the [proof map](lean/PROOF_MAP.md) for the hypotheses of each result.

## Reading guide

| Pages | Topic |
| --- | --- |
| 1–2 | Prime genera, growing systole, and the two Maass-form statements |
| 3 | Compactification and the variational comparison |
| 4–5 | Quantitative lower bound and the matching upper bound for the metric factor |
| 6 | Formal hypotheses and references |

To typeset the article, run `pdflatex main.tex` twice in this directory.
