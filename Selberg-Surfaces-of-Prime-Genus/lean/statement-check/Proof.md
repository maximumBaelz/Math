# Selberg surfaces in every prime genus

Minfeng Wu · The Hong Kong Polytechnic University · 30 December 2026

**Theorem.** For every prime $p$ there exists a connected, closed, oriented hyperbolic surface $X_p$ of curvature $-1$ with
$$
g(X_p)=p,\qquad \lambda_1(X_p)>\tfrac14.
$$
Here $\lambda_1$ denotes the first positive eigenvalue of the nonnegative Laplacian. The weak inequality alone answers [Hide, Macera and Thomas, Problem 1.3](https://arxiv.org/pdf/2508.14874#page=2), since the primes are unbounded.

## The arithmetic result used

We use the second conjunct of [Results.eigenvalue_one_quarter_implies_artin](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L152-L155) from [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). Here are the two consequences needed for weight-zero Maass cusp forms of level $D$ and trivial character.

1. **Lower bound.** A nonzero simultaneous Hecke eigenform away from $D$, with Laplace eigenvalue $\mu$, satisfies $\mu=1/4+t^2$ for some real $t$.
2. **Endpoint.** If $\mu=1/4$ and $\ell\mid D$ is prime, an eigenvalue of
   $$U_\ell f(z)=\ell^{-1/2}\sum_{b=0}^{\ell-1} f((z+b)/\ell)$$
   on such a form is either zero or a root of unity.

For the first consequence, evaluate the [forms field](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L25007-L25009) at $D$ and the trivial character. Apply the forward implication of the [first equivalence in eigenforms](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24951-L24952). The [input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L18060-L18070) allows arbitrary complex $\mu$. Extend the sequence of good-prime eigenvalues by zero at unused indices. Cuspidality gives the growth and integral conditions, since every cusp width divides $D$.

The second consequence follows from [Eigenvalues](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24969-L24971). At a prime $\ell\mid D$, the term with character value $\chi(\ell)$ vanishes in the [divisor-pair formula](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L24892-L24894), leaving the displayed normalization.

## Proof

Put $D=13p$ when $p\ne13$ and $D=5\cdot37$ when $p=13$. By [Voight, Main Theorem 14.1.3](https://jvoight.github.io/quat-book.pdf#page=230), there is a rational quaternion algebra $B$ ramified precisely at the two primes dividing $D$. It is a division algebra split at the real place. Choose a maximal order $\mathcal O$ and identify the projective group of its norm-one units with a cocompact lattice in $\mathrm{PSL}_2(\mathbb R)$. Its quotient
$$
X_p=(\mathcal O^1/\{\pm1\})\backslash\mathbb H
$$
is compact, connected and oriented.

A nontrivial elliptic element lifts to a norm-one unit of integral reduced trace $a$ with $|a|<2$. Its reduced characteristic polynomial $T^2-aT+1$ has discriminant $-4$ or $-3$. One ramified prime $q$ is $13$ or $37$, so $q\equiv1\pmod{12}$. Both discriminants are nonzero squares modulo $q$ and hence squares in $\mathbb Q_q$. The polynomial therefore has distinct central roots $r,s$ in $B\otimes_{\mathbb Q}\mathbb Q_q$. The identity $(u-r)(u-s)=0$ in this division algebra forces the unit $u$ to be scalar. A scalar has a repeated reduced root, a contradiction. Thus $X_p$ has no cone points.

By Gauss–Bonnet and the [maximal-order area formula, (2.1)](https://arxiv.org/pdf/math/9805018#page=3),
$$
4\pi(g(X_p)-1)=\operatorname{area}(X_p)
=\frac{\pi}{3}\prod_{\ell\mid D}(\ell-1)=4\pi(p-1).
$$
For $p=13$ the product is $4\cdot36=144$. Hence $g(X_p)=p$.

By [Bolte and Johansson, Theorem 5.1](https://arxiv.org/pdf/math/9805018#page=20), every positive Laplace eigenvalue $\mu$ of $X_p$ occurs on the weight-zero Maass newspace for $\Gamma_0(D)$ with trivial character. Choose a simultaneous Hecke newform of that eigenvalue. The first consequence above gives $\mu\ge1/4$. This already proves the existence claim in Problem 1.3.

Finally, $D>1$ is squarefree. For each prime $\ell\mid D$, [Atkin–Lehner theory in the normalization of Seymour-Howell, §2.4](https://arxiv.org/pdf/2201.08760#page=4) gives $U_\ell$-eigenvalue $\pm\ell^{-1/2}$ on this newform. Its modulus is strictly between zero and one, contradicting the second consequence if $\mu=1/4$. Thus $\lambda_1(X_p)>1/4$. $\square$

## Scope of the verification

This is a proof by citation of the stated arithmetic result and classical theorems. [Andrew V. Sutherland's record](https://math.mit.edu/~drew/gln/) concerns the upstream Lean statements. The [comparison log](https://math.mit.edu/~drew/gln/record/check-gln/Results-con-leche-compare/log) identifies the precise theorem above. The interpretation of its hypotheses, the application to these surfaces and the mathematical argument in this note remain subject to independent review. The accompanying local Lean checks keep the four classical inputs explicit. They do not recompile the upstream solution or certify this note end to end.

