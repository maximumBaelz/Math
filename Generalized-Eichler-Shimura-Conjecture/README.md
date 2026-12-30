# The Generalized Eichler–Shimura Conjecture over Arbitrary Number Fields

**Minfeng Wu** · The Hong Kong Polytechnic University · Research draft · 31 December 2026

[Read the paper](pdf/Eichler-Shimura-Number-Fields.pdf) · [LaTeX source](main.tex) · [Download the Lean companion](Eichler-Shimura-Lean-v3.zip) · [Browse Lean](lean/README.md) · [Verification report in Chinese](lean/REPORT.md) · [Checksums](SHA256SUMS)

## Main results

**Theorem 1 · The generalized Eichler–Shimura conjecture in weight two.** Let $K$ be any number field and let $g$ be the degree of the Hecke field of a weight-two cuspidal representation of $\mathrm{GL}_2$ over $K$. Using the weight-one theorem of [gln at revision 2e2c0bfdd88e](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) via the comparison in Section 2, the paper obtains a $K$-simple abelian variety $B$, unique up to compatible $K$-isogeny. Its dimension and conductor are determined by two alternatives.

| Endomorphism algebra over $K$ | Dimension of $B$ | Conductor of $B$ for a form of conductor $\mathfrak N$ |
| --- | --- | --- |
| The Hecke field | $g$ | $\mathfrak N^{g}$ |
| A quaternion division algebra over the Hecke field | $2g$ | $\mathfrak N^{2g}$ |

The Euler factors match at **every finite place**, including primes dividing the conductor, with multiplicity one in the first case and two in the second. For a rational Hecke field the two possibilities are an elliptic curve and a quaternionic abelian surface.

**When can the quaternionic case be ruled out?** A real place of $K$ or nonzero monodromy at a single finite place forces dimension $g$. For trivial central character, either of the following also suffices.

- A single finite component is discrete series.
- The conductor of the form is not a square ideal.

**Theorem 3 · A local result independent of the global correspondence.** Let $A$ be an abelian variety of dimension $2g$ over a finite extension of $\mathbb Q_p$. Suppose a quaternion division algebra with totally real centre of degree $g$ acts on $A$ over that field. Assume the determinant on each two-dimensional multiplicity space is cyclotomic. The local Galois image on the $\ell$-adic Tate module is then abelian for $\ell\ne p$, even in the presence of wild ramification. If the inertia image has order $m$, it is cyclic and a totally ramified cyclic extension of degree $m$ gives good reduction.

Sections 7 and 8 deduce Taylor's Conjecture 3 in ordinary cohomology from the same correspondence, with the standard Hecke operators and dimensions over $\mathbb Q$.

## From the formal statements to the classical theorem

Section 2 gives a written derivation from the [component and local-factor theorem](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L111-L120) and the [weight-one theorem](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean#L211-L221). It recovers the rational endomorphism centre, tangent eigenspaces and covariant Tate module, compares the two cuspidal models, and checks the dual, Frobenius and conductor conventions at ramified places. The rank-two argument distinguishes Steinberg and supercuspidal parameters.

## Verification status

The [independent verification report](https://math.mit.edu/~drew/gln/) and [statement comparison log](https://math.mit.edu/~drew/gln/record/check-gln/Results-con-leche-compare/log) concern the cited revision of `gln`. They do not certify the deductions in this draft. The new comparisons in Section 2 are mathematical arguments open to review. The local Lean checks use the upstream statement export, which contains proof placeholders. The general comparison on a common special fibre and the geometric comparison for Taylor's cohomology formulation still require inputs in the Lean development.

## Lean companion

The third edition extends the checks described in Section 9. The archive and its matching source tree retain the earlier title, *Eichler–Shimura over number fields and the quaternionic case*. The archive contains the source, the verification scripts, the check logs and a statement-by-statement report. The main arithmetic result is [`NumberFieldES.number_fields`](lean/ESNumberFields.lean). The stronger [`NumberFieldES.arithmetic_and_reduction`](lean/ESArithmeticReduction.lean) takes the cyclic norm and Rosati theorems as explicit inputs.

| Check | Result |
| --- | --- |
| Lean 4.34.1 with the pinned gln statement export | 317 files passed |
| Supplementary checks | 5 files passed |
| Independent Lean and Mathlib run | 91 of the 317 files passed without gln |

The audits found no new local axioms or direct proof placeholders. Of 3,245 theorem declarations, including generated auxiliaries, 666 inherit `sorryAx` through the external statement export. The three optional adapters under `full-gln` require a full gln proof build. They are excluded from the counts. The paper and formalization are open for review.

The [local embedding tests](lean/supplement/ESLocalDegreeOne.lean) and the [global deduction from local Tate data](lean/supplement/ESGlobalOfLocal.lean) are in the supplement. See the [main audit](lean/checks/statement.json), [supplementary audit](lean/checks/supplement.json) and [dependency table](lean/checks/theorems.tsv) for details. The files under `lean/` match the contents of `ESLean/` in the archive byte for byte.

## Building the paper

Run `pdflatex main.tex` three times with the newtx, microtype, hyperref and bookmark packages installed. The bibliography is included in the source.

OpenAI Codex assisted with the arguments, literature checks, formalization and drafting.
