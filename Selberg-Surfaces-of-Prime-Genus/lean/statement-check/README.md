# Checking the arithmetic input for the prime-genus construction

[The short proof](Proof.md) concerns [Problem 1.3](https://arxiv.org/pdf/2508.14874#page=2). The six-page note also treats a second family of surfaces and the sharp leading term of a metric estimate. The proof in the note cites the arithmetic theorem of [constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L152-L155).

## What the computer checks

1. The [independent comparison record](https://math.mit.edu/~drew/gln/record/check-gln/Results-con-leche-compare/log) includes `Results.eigenvalue_one_quarter_implies_artin`. [The verification page](https://math.mit.edu/~drew/gln/) documents the scope, command lines and hashes.
2. Our comparison reads the **type** of this declaration in the matching challenge file. The full statement is a conjunction of eight clauses. Its second conjunct supplies a pair for each positive level and Dirichlet character. The first member contains the real spectral parameter assertion, the second controls the bad-prime eigenvalue at the endpoint.
3. The transfer lemmas identify both relevant fields with our local definitions. The Lean proposition `SelbergLink.S` retains the entire good-prime equivalence at all levels. The lower bound in the paper uses one direction. `SelbergLink.original_problem` proves the required unbounded-genus conclusion. `SelbergLink.strong` proves the strict bound in every prime genus. `SelbergLink.filled_bound` uses only the first field for the second construction.

The authors deliberately leave proof placeholders in the challenge. As a result, even the type of the full statement depends on `sorryAx` in this environment. [StatementCheck.lean](StatementCheck.lean) shows this in the log and prints the projection term. [SelbergLink.lean](SelbergLink.lean) checks the twelve deductions separately and fails on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`. We do not apply its theorem as a proof. The solution checked by the independent kernels lives in a separate project. The classical inputs listed on page 6 remain explicit parameters of the local Lean theorems. See [the verification log](verification.log).

## Reproduction

Complete the [local verification](../README.md) with `--replay` first. Use the same build of Mathlib v4.34.1 and Lean 4.34.1. Download [Challenge.lean](https://raw.githubusercontent.com/constantterm/gln/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean) into this directory, preserving line endings. Its SHA-256 is `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`. From this directory run

```sh
python3 -B verify_link.py --bin /path/to/lean/bin --mathlib /path/to/mathlib4
```

The script checks the hash, builds the challenge statements, compiles both new modules and replays them with `leanchecker`. Warnings about missing proofs in Challenge.lean are expected. The recorded run reused the challenge object immediately after its successful local build. Omit `--cached-statement` for an independent build. Lean, Mathlib and the upstream solution are separate from this repository.
