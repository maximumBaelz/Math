# From the paper to Lean

[English paper](../pdf/Rainbow-and-Marked-Sunflowers.pdf) · [中文论文](../pdf/Rainbow-and-Marked-Sunflowers-zh.pdf) · [Build instructions](README.md)

Unless qualified, declaration names below belong to the `ALWZ` namespace.

| Paper | Lean declarations | Source |
| --- | --- | --- |
| §1. Width, sunflower and failure counts | `Width`, `Flower`, `Bound`, `failures` | [Basic](ALWZ/Basic.lean) |
| §1. Original events | `Original51`, `Original52`, `rainbow_iff_original`, `marked_iff_original` | [Literal](ALWZ/Literal.lean) |
| Theorem 1. Finite bounds | `count51`, `count52` | [Results](ALWZ/Results.lean) |
| Corollary 2. Uniform probability thresholds | `high_rainbow`, `high_probability`, `thresholds` | [Limits](ALWZ/Limits.lean), [Results](ALWZ/Results.lean) |
| Lemma 3. Color comparison | `compress`, `rainbow_merge`, `marked_merge` | [Compression](ALWZ/Compression.lean), [Patterns](ALWZ/Patterns.lean) |
| §§3–4. Preimages and counting | `single_fibre`, `marked_fibre`, `rainbow_count`, `marked_count` | [Fibres](ALWZ/Fibres.lean), [Counting](ALWZ/Counting.lean) |
| §5. Uniform sets and bounded width | `ExactThree`, `bound_of_exact`, `exact_of_finite` | [Classical](ALWZ/Classical.lean), [Restrict](ALWZ/Restrict.lean) |
| §5. Forward implication | `both_of_exact` | [Results](ALWZ/Results.lean) |
| §5. Converse implications | `finite_of_51`, `finite_of_52`, `iff51`, `iff52`, `experiments_iff` | [Equivalence](ALWZ/Equivalence.lean) |
| §6. Type comparison and specialization | `types_agree`, `via_upstream` | [Interface](ALWZ/Interface.lean) |

## Reading the probability formulas

For 5.1, divide `count51` by the family size and the number of three-colorings. For 5.2, `count52` sums the failed colorings over all targets. The denominator is the family size times the number of two-colorings. In `Original52` the trace is a proper subset of the target.

Both `Threshold51` and `Threshold52` quantify the minimum width before the ground type and the family. The common width threshold can depend on the error tolerance.

## Combined target

[Main.lean](Main.lean) declares `both`, `conjecture_51` and `conjecture_52`. It supplies [OpenAI's theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean) to `via_upstream` at universe zero. [Final.lean](verification/Final.lean) checks these statements against the expanded propositions. These two files fall outside the completed local checks described in the [verification report](../VERIFICATION.md).
