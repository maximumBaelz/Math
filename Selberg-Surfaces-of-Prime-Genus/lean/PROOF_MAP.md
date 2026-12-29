# From the paper to Lean

[Paper](../pdf/Selberg-AB.pdf) · [Main entry point](SelbergResults.lean) · [Reproduction instructions](README.md)

## Pages 1–2 · Prime genus and growing systole

| Claim | File and declaration |
| --- | --- |
| Construct the order family for two distinct ramified primes | [HilbertConstruction](HilbertConstruction.lean) · `Selberg.constructed_orders` |
| Realize each prime genus, given the area and genus formulas | [PrimeResults](PrimeResults.lean) · `Selberg.prime_geometric` |
| Recover the Maass inputs S and U from the local projections | [InterfaceCore](InterfaceCore.lean) · `Interface.Forms`, [Interface](Interface.lean) · `Interface.inputs` |
| Relate Petersson orthogonality to the pair of traces | [OrthogonalTrace](OrthogonalTrace.lean) · `Selberg.NewTrace.newAt_iff_orthogonal` |
| Exclude the endpoint on the new space | [TraceEndpoint](TraceEndpoint.lean) · `Selberg.NewTrace.exclude_endpoint` |
| Obtain the weak bound at unbounded prime genera using infinitely many levels | [PrimeResults](PrimeResults.lean) · `Selberg.original_question` |
| Obtain the strict bound for each prime and a sequence with growing systole | [SelbergResults](SelbergResults.lean) · `Selberg.prime_and_sequence` |
| Impose independent lower bounds for genus and systole | [PrimeResults](PrimeResults.lean) · `Selberg.A_unbounded` |

The classical inputs in `prime_and_sequence` are `CovolumeFormula`, `GaussBonnet`, `CompactSpectrum` and `SpectralTransfer`. The last is the inclusion of the positive spectrum in the orthogonal new spectrum. The alternative entry points in [PrimeResults](PrimeResults.lean) use the equality form, `Correspondence`. The genus convention in [Geometry](Geometry.lean) uses the rational dimension of the space of additive characters of the group, equal to twice the genus.

## Pages 3–5 · Principal modular curves

The declarations below are in `Fill.Surface` unless qualified otherwise.

| Claim | File and declaration |
| --- | --- |
| Pass from compactification and a disk cover to the uniformized metric | [UniformCover](UniformCover.lean) · `ModularCover.uniformized` |
| Prove the elementary estimate on page 3 | [SelbergResults](SelbergResults.lean) · `elementary_ratio` |
| Pass to the graph completion for the two Rayleigh quotients | [SobolevGraph](SobolevGraph.lean) · `cuspH1Gap_eq` and `filledH1Gap_eq` |
| Evaluate the lattice minimum | [RankinMinimum](RankinMinimum.lean) · `rankinValue` |
| Prove variational comparison and the strict metric estimate | [PrincipalResults](PrincipalResults.lean) · `theorem_B` |
| Obtain the spectral bounds and the least positive weak eigenvalue | [PrincipalResults](PrincipalResults.lean) · `B_under_S`, `B_least` and `B_closed` |
| Prove the estimate with remainder of order N⁻⁴ | [PrincipalMetric](PrincipalMetric.lean) · `family_sharp` |
| Identify the unique leading coefficient of the metric factor | [MetricLimit](MetricLimit.lean) · `normalized_limit` and `unique_coefficient` |
| Certify the decimal interval and the level 101 example | [L3Digits](L3Digits.lean) · `Fill.L3Digits.interval`, [PrincipalResults](PrincipalResults.lean) · `B_example` |
| Derive existence at unbounded genera | [SelbergResults](SelbergResults.lean) · `B_unbounded` |

For each level, the geometry starts with [ModularCover](UniformCover.lean), including the compactification, projection and cusp data, the extended action, and an unramified disk cover. The existence of these data is an input. The variational space is the graph closure of smooth mean-zero test functions in the function and gradient norms.

The spectral conclusion uses `Interface.FirstClause` and [Plancherel](Plancherel.lean), including the absence of nonconstant residual terms. Attainment by a least positive weak eigenvalue also uses [CompactResolution](Rellich.lean). The identification of the genus uses finite-area Gauss–Bonnet.

## Page 6 · Verification boundary

[Audit.lean](Audit.lean) prints the formal hypotheses. [InterfaceCore.lean](InterfaceCore.lean) records the upstream source locations. The project checks the implications from these local predicates. The [additional check](statement-check/README.md) compares the eight-part type and identifies the two fields with our local predicates. It uses the public challenge definitions and does not import the upstream solution. The alternative sufficient hypothesis on page 6 appears in [PrincipalResults](PrincipalResults.lean) as `infinitely_often`.
