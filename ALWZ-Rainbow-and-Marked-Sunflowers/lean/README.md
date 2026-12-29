# Checking the two sunflower reductions

Minfeng Wu · The Hong Kong Polytechnic University · 27 December 2026

[Paper and theorem map](PROOF_MAP.md) · [Recorded results](../VERIFICATION.md) · [Main statements](ALWZ/Results.lean)

## Inspect the records

From this directory, run `python -B verify.py` with Python 3.9 or newer. This offline check compares the external receipt, the transcribed type, the version pins and the recorded Lean output. The comparison against `FixedBase.lean` runs only when the optional upstream sources are present. Inspecting the records does not invoke Lean.

To verify all published files with GNU coreutils, run `sha256sum -c SHA256SUMS` in the parent directory.

## Rebuild the local proofs

Use Lean 4.34.1, Lake and `leanchecker`. The [manifest](lake-manifest.json) pins Mathlib and its dependencies. The first command requires network access on a fresh installation. No OpenAI source tree is needed for these checks.

```sh
lake exe cache get
lake --wfail build ALWZ
lake env leanchecker --verbose ALWZ
lake env leanchecker --verbose --fresh ALWZ
lake env lean -DautoImplicit=false -R verification -o .lake/build/lib/lean/PaperAudit.olean verification/PaperAudit.lean
```

The last command checks the expanded propositions and proof dependencies. It also produces the module imported by [Final.lean](verification/Final.lean). The recorded local build used local copies of the pinned packages via Lake path overrides. The published manifest uses the corresponding Git revisions.

## Prepare the optional external proof

The [classical theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean) comes from [OpenAI's Lean project](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean). Its import graph includes [Lemmata](https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c) and [FixedPointTheorems](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838). The source trees remain in their respective repositories.

The following Bash commands create three new checkouts and apply the two compatibility patches from OpenAI. Start in this directory after the local checks. Use a short working path on Windows.

```bash
set -e
src=$(mktemp -d)
checkout_pin() {
  git init -q "$src/$1"
  git -C "$src/$1" config core.autocrlf false
  git -C "$src/$1" fetch --depth=1 "https://github.com/$2.git" "$3"
  git -C "$src/$1" checkout -q --detach "$3"
}
checkout_pin math openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
checkout_pin lemmata ZIB-IOL/lemmata a2dd430f283febd755a6ee6932d0b0fdabfb330c
checkout_pin fixed harfe/fixed-point-theorems-lean4 770940ddf9878cf61952ed53d910b92bca841838
git -C "$src/lemmata" apply "$src/math/lean/patches/lemmata-lean4341.patch"
git -C "$src/fixed" apply "$src/math/lean/patches/fixed-point-theorems-lean4341.patch"
python -B prepare_upstream.py "$src/math/lean/OAI" "$src/lemmata/lean/Lemmata" "$src/fixed/FixedPointTheorems"
python -B verify.py
```

[prepare_upstream.py](prepare_upstream.py) follows the imports of `FixedBase`, normalizes CRLF to LF and checks the aggregate SHA-256 digest of 7,314 Lean sources against [the source audit](verification/upstream.json). It creates `upstream/lean` only after the comparison succeeds and refuses to overwrite an existing `upstream` directory. Use `--check-only` to compare without writing. The original source comparison used the upstream paths and Git blob IDs in [Plasma AI's manifest](https://github.com/plasma-ai/erdos-535/blob/f71f5b894d008b4ddafe13754b350b7fb3417692/blueprint/port-manifest.tsv).

## Build the combined proof

This last stage is substantially larger than the local reduction. Its completion is **not** part of the recorded results.

```sh
lake build Main
lake env lean -DautoImplicit=false verification/Final.lean
lake env leanchecker --verbose Main
```

Check the exit status of each command. [Main.lean](Main.lean) prints the axiom dependencies of `ALWZ.both`, `ALWZ.conjecture_51` and `ALWZ.conjecture_52`. The expected set is `propext`, `Classical.choice` and `Quot.sound`. The audit checks the direct reference to the imported theorem and verifies the expanded statements. The last command replays `Main` with its imports in scope. The fresh replay from the first stage covers `ALWZ` and its dependencies.
