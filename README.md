# [The Generalized Eichler–Shimura Conjecture over Arbitrary Number Fields](Generalized-Eichler-Shimura-Conjecture/)

**Minfeng Wu** · The Hong Kong Polytechnic University · Research draft · 31 December 2026

[**Read the paper (PDF)**](Generalized-Eichler-Shimura-Conjecture/pdf/Eichler-Shimura-Number-Fields.pdf) · [Main results](Generalized-Eichler-Shimura-Conjecture/README.md#main-results) · [Lean companion](Generalized-Eichler-Shimura-Conjecture/lean/) · [Verification status](Generalized-Eichler-Shimura-Conjecture/README.md#verification-status)

**When does a weight-two form with rational Hecke field come from an elliptic curve?** Over some imaginary quadratic fields, the associated variety can instead be an abelian surface with quaternionic multiplication.

The paper treats **arbitrary number fields** and coefficient fields of any degree. Using the weight-one theorem of [gln](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474), it identifies the associated abelian variety up to compatible isogeny, determines its conductor and matches its Euler factors at every finite place. Section 2 derives the classical formulation from the cited formal statements.

**A single finite place can rule out the quaternionic case.** For a form with trivial central character, one finite discrete-series component suffices. The local theorem behind this criterion is independent of the global correspondence and covers wild ramification.

## [The Brumer–Kramer Paramodular Conjecture and the Quaternionic Sign](Brumer-Kramer-Paramodular-Conjecture/)

**Minfeng Wu** · The Hong Kong Polytechnic University · Research draft · 31 December 2026

[**Read the paper (PDF)**](Brumer-Kramer-Paramodular-Conjecture/pdf/Brumer-Kramer-Paramodular-Conjecture.pdf) · [LaTeX source](Brumer-Kramer-Paramodular-Conjecture/main.tex) · [Lean companion](Brumer-Kramer-Paramodular-Conjecture/lean/) · [Verification report](Brumer-Kramer-Paramodular-Conjecture/VERIFICATION.md)

**Which quaternionic fourfolds can occur?** The paper gives an explicit family of odd-level counterexamples to the unrestricted reading of [Brumer–Kramer 8.2](https://arxiv.org/pdf/1004.4699v4#page=46), using the quaternion group construction of [Boxer, Calegari, Gee and Pilloni](https://arxiv.org/pdf/1812.09269#page=276). Only the indefinite case can match a paramodular spin representation.

For the **indefinite formulation**, the paper proves both directions at every level using the weight-one and functoriality theorems of [gln](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). Section 4 relates the Galois pairing to the pole of the partial exterior-square function. The proof compares the conductor and every finite Euler factor. Given a match, a finite test distinguishes the surface and fourfold branches.

## [Stable Periodic Navier–Stokes Blowup from One Fourier Annulus](Navier-Stokes-Blowup-from-One-Fourier-Annulus/)

**Minfeng Wu** · The Hong Kong Polytechnic University · Research draft · 1 January 2027

[**Read the paper (PDF)**](Navier-Stokes-Blowup-from-One-Fourier-Annulus/pdf/Stable-Fourier-Blowup.pdf) · [LaTeX source](Navier-Stokes-Blowup-from-One-Fourier-Annulus/main.tex) · [Verification status](Navier-Stokes-Blowup-from-One-Fourier-Annulus/README.md#verification-status)

**Can a finite set of Fourier modes trigger blowup in arbitrarily short time?** The paper applies [OpenAI’s periodic drift criterion](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NavierStokes/Periodization/Launch.lean#L23-L58) to the unforced three-dimensional Navier–Stokes equations on the unit torus. It constructs initial data supported in a single Fourier annulus and proves that the lifespan bounds persist under two classes of perturbations.

## [Seven Colours in the Plane without the Axiom of Choice](Hadwiger-Nelson-without-the-Axiom-of-Choice/)

**Minfeng Wu** · The Hong Kong Polytechnic University · Research draft · 1 January 2027

[**Read the paper (PDF)**](Hadwiger-Nelson-without-the-Axiom-of-Choice/pdf/Plane-ZF.pdf) · [LaTeX source](Hadwiger-Nelson-without-the-Axiom-of-Choice/main.tex) · [Verification status](Hadwiger-Nelson-without-the-Axiom-of-Choice/README.md#verification-status)

**Does the Hadwiger–Nelson problem have the same answer without the axiom of choice?** The paper proves in ZF that the plane requires exactly seven colours. It applies [OpenAI’s lower bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-chromatic-number-of-the-Euclidean-plane-is-seven-December-9-2026/paper.pdf) inside Gödel’s constructible universe to obtain a finite seven-chromatic unit-distance graph with real algebraic coordinates.

## Other papers

### [Selberg surfaces of every prime genus](Selberg-Surfaces-of-Every-Prime-Genus/)

For every prime $p$, the paper constructs a closed hyperbolic surface of genus $p$ with first positive Laplace eigenvalue $\lambda_1>1/4$. The construction uses the Maass-form result from [gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L152-L155) and addresses [Problem 1.3 of Hide, Macera and Thomas](https://arxiv.org/pdf/2508.14874#page=2).

[Paper (PDF)](Selberg-Surfaces-of-Every-Prime-Genus/pdf/Selberg-AB.pdf) · [Lean proofs](Selberg-Surfaces-of-Every-Prime-Genus/lean/) · [Verification report](Selberg-Surfaces-of-Every-Prime-Genus/VERIFICATION.md)

### [Sunflower conjectures 5.1 and 5.2 of Alweiss, Lovett, Wu and Zhang](ALWZ-Sunflower-Conjectures-5.1-and-5.2/)

The paper derives both [ALWZ coloring conjectures](https://arxiv.org/pdf/1908.08483#page=15) from the exponential bound for three-petal sunflowers. It bounds the failure probability in each experiment and shows that either conjecture implies the three-petal bound.

[Paper (PDF)](ALWZ-Sunflower-Conjectures-5.1-and-5.2/pdf/Rainbow-and-Marked-Sunflowers.pdf) · [中文论文](ALWZ-Sunflower-Conjectures-5.1-and-5.2/pdf/Rainbow-and-Marked-Sunflowers-zh.pdf) · [Lean proofs](ALWZ-Sunflower-Conjectures-5.1-and-5.2/lean/) · [Verification report](ALWZ-Sunflower-Conjectures-5.1-and-5.2/VERIFICATION.md)

### [Counterexamples to the structural rank conjecture of Burungale, Skinner and Wan](Counterexamples-to-BSW-Conjecture-5.2/)

Two independent points on the square of an elliptic curve give a 2-adic logarithm matrix of **rank one and rational structural rank two**. This contradicts [BSW Conjecture 5.2](https://arxiv.org/abs/2603.20886) with rational structural rank. The paper also gives a family of absolutely simple Jacobians whose two ranks differ in every algebraic basis of invariant differentials.

[Paper (PDF)](Counterexamples-to-BSW-Conjecture-5.2/pdf/Structural-Rank-Minfeng-Wu.pdf) · [Lean proofs](Counterexamples-to-BSW-Conjecture-5.2/lean/) · [Verification report](Counterexamples-to-BSW-Conjecture-5.2/VERIFICATION.md)

---

[Archive with the original directory names](https://github.com/maximumBaelz/Math/tree/b3766de401789857da26ffb057f5488c56cb4e31)
