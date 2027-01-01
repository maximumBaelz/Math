# Seven Colours in the Plane without the Axiom of Choice

**Minfeng Wu** · The Hong Kong Polytechnic University · Research draft · 1 January 2027

[**Read the paper (PDF)**](pdf/Plane-ZF.pdf) · [LaTeX source](main.tex) · [File checksums](SHA256SUMS)

**Does the plane still require seven colours if we drop the axiom of choice?** Yes. In ZF, the unit-distance graph of the Euclidean plane has chromatic number seven. The same holds for the plane over the real algebraic numbers.

## Proof

Theorem 1 uses [OpenAI’s ZFC lower bound, Theorem 1.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-chromatic-number-of-the-Euclidean-plane-is-seven-December-9-2026/paper.pdf), which rules out arbitrary six-colourings. Lemma 2 applies that proof in Gödel’s constructible universe $L$. Compactness in $L$ gives a finite graph that cannot be six-coloured. Quantifier elimination over real closed fields gives a realization with real algebraic coordinates. The finite graph and its coordinates can then be interpreted in the ambient universe. For the upper bound, Lemma 3 gives an explicit Borel seven-colouring in ZF.

## A contrast on the rational plane

Forbidding distance one on the rational plane requires only two colours. Forbidding every distance in $[1,1+\delta]$ requires seven whenever $0<\delta\leq\sqrt{7}/2-1$. Corollary 4 proves the interval result for every dense subset of the plane.

## Verification status

This is a written proof drawing on the cited preprint. The ZFC lower bound has not been independently reverified here. The ZF argument has not been formalized in Lean. The paper proves that a finite witness exists without giving its coordinates or a bound on its size.

## Building the paper

Run `latexmk -pdf main.tex` in this directory. The bibliography is included in the source.
