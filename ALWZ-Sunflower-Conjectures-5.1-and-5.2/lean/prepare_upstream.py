"""Collect the imports of FixedBase from three local, patched source trees.

Use the pinned revisions and compatibility patches listed in README.md.
This command works offline and never runs Lean.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^[ \t]*(?:(?:public|meta|private)[ \t]+)*import[ \t]+([\w.]+)", re.M)


def collect(roots, entry):
    pending = {entry}
    sources = {}
    while pending:
        module = pending.pop()
        parts = module.split(".")
        if parts[0] in ("Init", "Lean", "Std", "Mathlib"):
            continue
        if parts[0] not in roots or not all(parts):
            raise ValueError(f"Unexpected import {module!r}")
        rel = Path(*parts).with_suffix(".lean")
        if rel in sources:
            continue
        path = roots[parts[0]].parent / rel
        data = path.read_bytes().replace(b"\r\n", b"\n")
        sources[rel] = data
        pending.update(IMPORT.findall(data.decode("utf-8")))
    return sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("OAI", "Lemmata", "FixedPointTheorems"):
        parser.add_argument(name, type=Path, help=f"Path to the {name} directory")
    parser.add_argument("--check-only", action="store_true", help="Check without copying")
    args = parser.parse_args()
    roots = {k: v.resolve() for k, v in vars(args).items() if k != "check_only"}
    if any(v.name != k or not v.is_dir() for k, v in roots.items()):
        parser.error("Expected OAI, Lemmata and FixedPointTheorems directories, in that order")
    report = json.loads((ROOT / "verification/upstream.json").read_bytes())
    sources = collect(roots, report["entry"])
    checksum = hashlib.sha256()
    for rel in sorted(sources, key=lambda p: p.as_posix()):
        checksum.update(rel.as_posix().encode("utf-8") + b"\0" + hashlib.sha256(sources[rel]).digest())
    if len(sources) != report["reachable_modules"] or checksum.hexdigest() != report["source_tree_sha256"]:
        raise ValueError("Source mismatch. Check all three revisions and both compatibility patches.")
    print(f"PASS  {len(sources):,} upstream Lean files match the audited source tree")
    if args.check_only:
        return
    dest = ROOT / "upstream"
    dest.mkdir(exist_ok=False)
    for rel, data in sources.items():
        path = dest / "lean" / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as f:
            f.write(data)
    print(f"Prepared {dest}. Run python -B verify.py before building Main.")


if __name__ == "__main__":
    main()
