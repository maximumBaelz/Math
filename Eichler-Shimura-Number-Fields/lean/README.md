# Eichler–Shimura over number fields and the quaternionic case

Lean companion to Minfeng Wu's research draft of 30 December 2026, third local edition.

The [verification report in Chinese](REPORT.md) maps the formal results to the paper. Start with [ESArithmeticReduction.lean](ESArithmeticReduction.lean) for the strongest combined statement. [ESNumberFields.lean](ESNumberFields.lean) gives the arithmetic result without the two supplementary gln statements. The arithmetic construction uses the correspondence in gln. This package does not prove that correspondence independently.

## What the main files prove

All theorem names below are in the namespace `NumberFieldES`.

| Entry point | Conclusions | Inputs to notice |
| --- | --- | --- |
| [`number_fields`](ESNumberFields.lean) | One matched pair with its coefficient field, algebra, local parameters, Euler factors, conductor and degree restrictions. | A form satisfying [`ParallelTwo`](ArbitraryES.lean) over a number field in the upstream model. |
| [`arithmetic_and_reduction`](ESArithmeticReduction.lean) | At index two the variety has potentially good reduction everywhere and all local monodromy operators vanish. At trivial central character the bad Euler polynomials equal one and all possible odd conductor exponents lie above a single rational prime. | The cyclic norm theorem and the Rosati theorem, both explicit parameters. |
| [`residual_comparison`](ESResidualCriteria.lean) | Principal parameters, even exponents and a global cyclic extension giving good reduction in the quaternionic case with trivial central character. | A common geometric model at each [residual place](ResidualA.lean) suffices. No model is needed when the residual set is empty. |
| [`two_characteristics`](ESGlobalCyclic.lean) | Local restrictions and cyclic good reduction without a separate comparison hypothesis. | If the index is two, the algebra must remain nonsplit at two distinct rational residue characteristics. |
| [`cyclic_outside`](ESCyclicComplement.lean) | For any set disjoint from the residual places, one cyclic extension gives good reduction over that set. The degree is the least common multiple of the indicated inertia orders or, in the exceptional case, twice that number. | The same two supplementary theorems, the matched arithmetic and algebra data, trivial central character and index two. |
| [`Taylor.taylor_from_single_parameters`](ESTaylorSingleParameters.lean) | A matched form and a power of the abelian variety with smooth proper models and the square-norm formula for point counts. | Period, boundary, realization, Hecke and spectral data appear in the theorem signature. These include comparisons with the intended geometric cohomology. |

The first 242 Lean files and the verifier are identical to those in the second edition. The seven audit files have different scopes. Only [ExtendedAudit](ExtendedAudit.lean) and [PureAudit](PureAudit.lean) cover this edition.

## Reproduction

Use Python 3.10 or newer, Lean 4.34.1 and a built [Mathlib v4.34.1](https://github.com/leanprover-community/mathlib4/tree/v4.34.1). The [pinned gln tree](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) provides [Challenge.lean](https://raw.githubusercontent.com/constantterm/gln/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean). Preserve the upstream bytes. The package contains a [small type comparison](supplement/RosatiTypeCheck01.lean) with selected definitions from gln. See its [attribution](supplement/NOTICE) and [license](supplement/LICENSE-gln). The external statement file and proof library are excluded.

Run each command with a fresh output directory and absolute paths. The script makes no network requests. Add `--bin /path/to/lean/bin` if needed. Only resume a build with the same inputs and dependencies.

```sh
python -B verify.py --mathlib /path/to/mathlib --math-only --out /path/to/run-math
python -B verify.py --mathlib /path/to/mathlib --challenge /path/to/Challenge.lean --out /path/to/run-statement
```

The second command includes compilation of the external statement source. The recorded statement run used `--prebuilt` with a previously compiled Windows object next to that file. Both hashes are checked by the script. A run rebuilding the statement will also record the external file as a separate build target.

After a successful statement build, rerun the [supplement](checks/supplement.json) in a fresh directory using

```sh
python -B supplement/verify_supplement.py --statement /path/to/run-statement --mathlib /path/to/mathlib --out /path/to/run-supplement
```

The [two-statement check](supplement/ESFromGlnStatements.lean) accepts both source signatures as parameters. It converts them to the hypotheses of `arithmetic_and_reduction`. [Local embeddings](supplement/ESLocalDegreeOne.lean) give a further test for the conductor and index. In particular, for rational coefficients and trivial central character, embeddings of the base field into both the 2-adic and the 3-adic fields force index one whenever the conductor is nonsquare. [Global good reduction](supplement/ESGlobalOfLocal.lean) derives Corollary 5 from potential good reduction and the specified local Tate conclusions, using one auxiliary prime per bad place. [SupplementAudit](supplement/SupplementAudit.lean) checks all four supplementary modules for direct local placeholders and nonstandard axioms.

The optional command below is for an already built, pinned gln checkout, run from its root. This path has **not** been tested here. The verifier switches the imports to `Results.All` only in the new build directory and skips the statement-specific scan. Resolving any proof-library compatibility issues and reviewing the classical input data remain separate tasks.

```sh
lake env python -B /path/to/ESLean/verify.py --full --out /path/to/run-full
```

The two supplemental files ESLocalDegreeOne and ESGlobalOfLocal can be compiled separately against the full build. Keep the extracted statements out of that environment.

In the full build only, compile the optional [norm adapter](full-gln/ESHasseFull.lean), [Rosati adapter](full-gln/ESFullRosati.lean) and [combined theorem](full-gln/ESFull.lean) in that order. For example, from a POSIX shell in the pinned gln root with the full proof library built, after the full command above, use

```sh
ES=/absolute/path/to/ESLean
OUT=/absolute/path/to/run-full
export ES OUT
lake env sh -ec '
  export LEAN_PATH="$OUT:$LEAN_PATH"
  cd "$OUT"
  for m in ESHasseFull ESFullRosati ESFull
  do
    test ! -e "$m.lean"
    cp "$ES/full-gln/$m.lean" .
    lean -o "$m.olean" "$m.lean"
  done
'
```

Review the output of `#print axioms` before interpreting a full run. The three optional files are excluded from both recorded totals.

## Interpreting the checks

[ExtendedAudit](ExtendedAudit.lean) examines the mathematical modules. It rejects local axiom declarations and direct references to proof placeholders, including in automatically generated declarations. It applies `Lean.collectAxioms` to every theorem and counts those inheriting `sorryAx`. [PureAudit](PureAudit.lean) also rejects inherited placeholders in the modules built independently of gln.

[Selected results](checks/theorems.tsv) have three counts. They give the number of distinct upstream declarations with a direct placeholder reachable from the type, the whole declaration, and the proof only. The [detailed list](checks/upstream.tsv) names them. The traversal follows local mathematical modules and the pinned statement module, trusting Lean and Mathlib. The presence of an explicit hypothesis in a theorem type is a separate question from axiom dependence.

The [statement run](checks/statement.json) and [independent run](checks/mathlib.json) record source, object and log digests. The [checksums](SHA256SUMS) cover the distributed files except the checksum list itself. Compiled objects are excluded.
