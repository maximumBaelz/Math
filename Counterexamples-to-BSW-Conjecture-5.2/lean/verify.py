"""Run the project checks, or check the accompanying transcripts with --recorded."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MODULES = (
    "OrbitRanks", "DyadicCurve", "Products", "Logarithms", "Transversal",
    "Evaluation", "PointOrbits", "BasisChange",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COUNT = 117


def require(ok, detail):
    if not ok:
        raise SystemExit(detail)


def run(name, args, recorded):
    if recorded:
        return (ROOT / "verification" / (name + ".txt")).read_text(encoding="utf-8")
    print(" ".join(args), flush=True)
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "3")
    result = subprocess.run(
        args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8", errors="replace", env=env, check=False,
    )
    if result.returncode:
        print(result.stdout)
        raise SystemExit(result.returncode)
    return result.stdout


def check_digests():
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, item = line.split("  ", 1)
        actual = hashlib.sha256((ROOT / item).read_bytes()).hexdigest()
        require(actual == digest, "Digest mismatch for " + item)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recorded", action="store_true",
                        help="Check files and saved transcripts only. Do not invoke Lake.")
    saved = parser.parse_args().recorded
    if saved:
        check_digests()
    build = run("build", ["lake", "build"], saved)
    if saved:
        require("Build completed successfully" in build, "No recorded build success")
    wanted = re.findall(r"^#print axioms (\S+)$",
                        (ROOT / "Audit.lean").read_text(encoding="utf-8"), re.M)
    public = []
    for module in MODULES:
        source = (ROOT / (module + ".lean")).read_text(encoding="utf-8")
        namespace = "OrbitRanks."
        if module in ("DyadicCurve", "Products", "Logarithms"):
            namespace += "DyadicCurve."
        elif module == "BasisChange":
            namespace += "BasisChange."
        found = re.findall(r"^(?:theorem|lemma) (\S+)", source, re.M)
        public.extend(namespace + theorem for theorem in found)
    require(len(set(wanted)) == len(wanted) == COUNT, "Invalid declaration list")
    require(sorted(public) == sorted(wanted), "Source and audit declarations differ")
    audit = run("axioms", ["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"], saved)
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", audit, re.M)
    require(sorted(wanted) == sorted(n for n, _ in reports), "Incomplete axiom report")
    for name, names in reports:
        unknown = set(names.split(", ")) - AXIOMS
        require(not unknown, f"Unexpected axioms for {name} {unknown}")
    print(f"Checked {len(reports)} declarations.", flush=True)
    kernel = run("kernel", ["lake", "env", "leanchecker", "--verbose", *MODULES], saved)
    replayed = re.findall(r"^replaying (\S+)", kernel, re.M)
    require(sorted(MODULES) == sorted(replayed), "Incomplete kernel replay")
    if saved:
        print("Recorded transcripts and file digests agree. No Lean command was run.")
    else:
        print("Build, declaration audit and kernel replay passed.")


if __name__ == "__main__":
    main()
