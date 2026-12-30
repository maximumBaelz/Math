"""Compile the companion in an existing Lean + mathlib v4.34.1 environment.

With no argument, compile only the three standalone modules.
With a pinned Challenge.lean, compile it first and then all eight modules.
The optional --use-olean skips the interface build for a trusted local cache.
No network or installation steps.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

PIN = "7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d"
STANDALONE = ("BKQuaternion", "BKPairing", "BKCorner")
RELATIVE = ("BKRank", "BKInfinity", "BKExterior", "BKArithmetic", "BKAudit")
ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("challenge", nargs="?", type=Path)
    ap.add_argument("--use-olean", action="store_true",
                    help="trust the existing Challenge.olean next to the given source")
    ap.add_argument("--jobs", default=2, type=int, help="threads per Lean process")
    options = ap.parse_args()
    if options.use_olean and not options.challenge:
        ap.error("--use-olean requires the source path")
    lean = shutil.which("lean")
    if not lean:
        ap.error("run in an environment containing lean and mathlib 4.34.1")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.34.1," not in version:
        ap.error("expected Lean 4.34.1, got " + version)
    print(version, flush=True)
    sources = ROOT / "lean"
    challenge = options.challenge.resolve() if options.challenge else None
    original = Path.cwd()
    paths = [str((original / p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    if challenge:
        if challenge.name != "Challenge.lean" or digest(challenge) != PIN:
            ap.error("expected the pinned Challenge.lean, checked by SHA-256")
        print("Challenge.lean SHA-256", PIN, flush=True)
    with tempfile.TemporaryDirectory(prefix="bk-") as tmp:
        out = Path(tmp).resolve()
        env = os.environ.copy()
        if challenge and options.use_olean:
            cached = challenge.with_suffix(".olean")
            print("Using a prebuilt statement interface. Local .olean SHA-256", digest(cached), flush=True)
            paths.insert(0, str(cached.parent))
        env["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)

        def build(src):
            print("\n" + src.name + "  SHA-256 " + digest(src), flush=True)
            cmd = [lean, "-j" + str(options.jobs), "-o", str(out / (src.stem + ".olean")), src.name]
            p = subprocess.run(cmd, cwd=src.parent, env=env, encoding="utf-8",
                               errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.returncode or src.name != "Challenge.lean":
                print(p.stdout.rstrip(), flush=True)
            p.check_returncode()
            if src.stem in STANDALONE and ("sorryAx" in p.stdout or "depends on axioms" not in p.stdout):
                raise RuntimeError("unexpected standalone axiom report")
            if src.stem == "BKArithmetic" and "sorryAx" not in p.stdout:
                raise RuntimeError("unexpected interface report, check the pinned setup")
            print("PASS  elaboration and kernel checking relative to imports", flush=True)

        for name in STANDALONE:
            build(sources / (name + ".lean"))
        if challenge:
            if not options.use_olean:
                build(challenge)
            for name in RELATIVE:
                build(sources / (name + ".lean"))
            print("\nEight companion modules checked. Challenge includes placeholders.")
        else:
            print("\nThree standalone modules checked. No Challenge interface was used.")


if __name__ == "__main__":
    main()
