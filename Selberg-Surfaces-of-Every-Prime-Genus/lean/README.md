# Checking the Selberg surface proofs

Minfeng Wu · The Hong Kong Polytechnic University · 30 December 2026

[Main statements](SelbergResults.lean) · [Paper and theorem map](PROOF_MAP.md) · [Audit](Audit.lean) · [Recorded checks](../VERIFICATION.md)

## Prerequisites

Use Python 3.9 or newer, Lean 4.34.1 with `leanchecker`, and a prebuilt [Mathlib v4.34.1](https://github.com/leanprover-community/mathlib4/tree/v4.34.1) checkout with its Lake dependencies. The script uses the Mathlib checkout whose root contains `lean-toolchain` and `.lake`. It requires the compiled library files under `.lake/build/lib/lean` in the checkout and in its dependency packages.

If Mathlib is not built, run `lake exe cache get` in that checkout first. The verification script itself does not fetch dependencies or build the upstream Maass-form project.

## Run the checks

From this directory, replace the two paths with the directory containing the Lean executables and the root of the Mathlib checkout.

```sh
python3 -B verify.py --bin /path/to/lean/bin --mathlib /path/to/mathlib4 --jobs 3 --replay
```

On Windows, use `python` and quote both paths. For a quick test, add `--targets Profile` to the same command. The full audit requires the run without a target filter.

- The default run builds all local sources in dependency order with warnings treated as errors.
- `--replay` runs the Lean kernel checker for each local proof module. [Audit.lean](Audit.lean) runs separately during compilation and prints the main signatures, assumptions and axiom dependencies.
- Build products are written to `tmp/proof-check/`. Full runs write their own `tmp/verification.json`. The [published records](verification/) remain unchanged.
- `--resume` reuses matching local records. Use it only with the same compiler, Mathlib build and dependency environment. Omit it for an independent rebuild.

The portable runner requires explicit tool paths and places generated records under `tmp/`. The original checks used machine-specific defaults. All published Lean sources retain their checked bytes, including line endings.

See the [attribution notice](NOTICE.md) for the local interface definitions.

## Check the upstream statement

After a full run with `--replay`, follow the [statement comparison instructions](statement-check/README.md). This separate step checks the eight-part type and the projections to the inputs of the local theorems. The primary audit covers the top-level Lean modules in this directory.
