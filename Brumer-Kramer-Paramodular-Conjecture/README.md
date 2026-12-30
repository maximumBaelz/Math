# The Brumer–Kramer Paramodular Conjecture and the Quaternionic Sign

**Minfeng Wu** · The Hong Kong Polytechnic University · 31 December 2026

[**Paper (PDF)**](pdf/Brumer-Kramer-Paramodular-Conjecture.pdf) · [LaTeX source](main.tex) · [Lean companion](lean/) · [Verification report](VERIFICATION.md) · [Exact example](checks/verify_example.py)

This research draft asks when the four-dimensional constituent of an abelian variety over $\mathbb Q$ can occur as the spin representation of a weight-two paramodular newform. The decisive invariant is whether a pairing with the cyclotomic multiplier is alternating or symmetric.

## Results

| Result | Scope | Dependencies |
| --- | --- | --- |
| **Theorem A**, §§2–3 | Excludes definite quaternionic multiplication, even for a match at almost all primes. Gives counterexamples to the unrestricted reading at infinitely many odd levels. | Faltings, Rosati positivity and the standard spin Galois representation. Independent of `gln`. |
| **Theorem B**, §§4–6 | Proves the indefinite formulation at every positive level, including ramified Euler factors and exact conductors. | Uses the weight-one and functoriality theorems of `gln`, together with classical packet and newform theorems. Of the two propositions in §4, the form-to-variety direction needs only Proposition I. |
| **Propositions 7.1 and 7.2** | Reconstruct the local quaternion classes from the trace and give a terminating test for the surface or fourfold branch. | Assume a match exists for the given form. The finite search is a theoretical algorithm with an impractical bound. |

### Which formulation?

[Definition 8.1(i) and Conjecture 8.2 of Brumer and Kramer, arXiv v4](https://arxiv.org/pdf/1004.4699v4#page=46) require a nonsplit quaternion algebra over $\mathbb Q$. A division algebra over $\mathbb Q$ can split over $\mathbb R$ (indefinite) or remain division there (definite). [Florit, Conjecture 0.0.7](https://enricflorit.com/assets/Thesis/EFZ-thesis.pdf#page=18) explicitly imposes the indefinite condition.

The historical distinction matters. [Calegari](https://galoisrepresentations.org/2018/01/15/the-paramodular-conjecture-is-false-for-trivial-reasons/) and [Boxer, Calegari, Gee and Pilloni, §§10.3–10.4](https://arxiv.org/pdf/1812.09269#page=276) already describe the obstruction and the $Q_8$ construction. Their type II examples explain why restricting to surfaces misses forms. Their type III example explains why adding all quaternionic fourfolds includes too much. No priority is claimed for those observations.

The explicit type III realization here twists the fourth power of $y^2+y=x^3-x^2$ using a $Q_8$ extension ramified only at $5$ and $41$. The first displayed level is $N_0=11^2\cdot205^4=213{,}698{,}175{,}625$. The fourfold has conductor $N_0^2$. Quadratic twisting gives further levels $N_0m^4$ with the restrictions in Theorem A.

### What does the indefinite formulation say?

Let $\mathcal P_N$ denote the rational, nonlift paramodular new lines of weight two and exact level $N$. By Theorem B each line has a unique matching $\mathbb Q$-isogeny class, and every class in the following two rows occurs.

| Arithmetic object $C$ | Conductor | $L_p(C,s)$ at every finite prime |
| --- | --- | --- |
| Abelian surface with $\operatorname{End}_{\mathbb Q} C=\mathbb Z$ | $N$ | $L_p(f,s,\mathrm{spin})$ |
| Simple abelian fourfold with indefinite quaternion division algebra of rational endomorphisms | $N^2$ | $L_p(f,s,\mathrm{spin})^2$ |

Section 4 derives Proposition I from the [weight-one theorem](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L211-L221) and [component statements](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L111-L120). Proposition II uses the [functoriality theorem](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L170-L172) and its [isobaric square criterion](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L25238-L25246). The proof identifies the dual Tate constituent by its Frobenius polynomials and relates the trivial summand of the unitary exterior square to a pole at 1. Section 5 treats the classical packet and newform comparison.

## Verification status

The companion contains three standalone Lean modules and five modules using the pinned comparator interface. The latter inherit `sorryAx` from that interface. The complete paramodular theorem has no end-to-end Lean certificate here. The [report](VERIFICATION.md) lists the exact claims tested, the remaining mathematical arguments, the upstream revision and the reproduction commands.

OpenAI Codex assisted with mathematical arguments, source research, drafting, programming and checks. This draft is open to independent review.
