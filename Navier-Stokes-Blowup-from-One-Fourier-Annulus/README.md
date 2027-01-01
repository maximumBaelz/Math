# Stable Periodic Navier–Stokes Blowup from One Fourier Annulus

**Minfeng Wu** · The Hong Kong Polytechnic University · Research draft · 1 January 2027

[**Read the paper (PDF)**](pdf/Stable-Fourier-Blowup.pdf) · [LaTeX source](main.tex) · [File checksums](SHA256SUMS)

## Main results

The paper studies the unforced three-dimensional Navier–Stokes equations on the unit torus. It uses the [periodic drift criterion](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NavierStokes/Periodization/Launch.lean#L23-L58) from OpenAI’s Lean development, pinned to revision [`a2bbc6fd79ca`](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185).

**Theorem 1.** For any positive viscosity and any positive time limit, there is a real divergence-free trigonometric polynomial whose classical solution blows up before that limit. The proof evolves the discarded Fourier modes by the heat equation and treats the resulting field as a small drift.

**Theorem 2.** For each fixed viscosity $\nu>0$ and all sufficiently large integers $N$, one can choose a polynomial $P_N$ supported on $N\leq |n|\leq KN$. Its kinetic energy is $O_\nu(N^{-1})$. The lifespan of $P_N+g+h$ remains comparable to $1/(\nu N^2)$ for all smooth divergence-free perturbations satisfying

$$
\lVert g\rVert_{\infty}\le c\nu N,\qquad
\lVert h\rVert_{L^{3,\infty}}\le c\nu.
$$

The frequency restriction applies only to the initial data $P_N$. The construction preserves any prescribed finite set of low modes when added to a fixed smooth background at sufficiently large $N$.

## Verification status

Section 6 of the paper distinguishes the upstream build from the local Lean checks. The nine modules deriving Theorem 1 from a construction instance were compiled and replayed with `leanchecker`. The final file combining those modules with the upstream `Solo` instance has not been run. Theorem 2 and the corollaries have proofs on paper only.

## Building the paper

Run `latexmk -pdf main.tex` from this directory. The bibliography is included in the source.
