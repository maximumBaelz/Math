"""Compare the public challenge statement with the Selberg project. Offline."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HASH = "7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d"
root = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("--bin", type=Path, required=True, help="Lean 4.34.1 bin directory")
ap.add_argument("--mathlib", type=Path, required=True, help="built Mathlib v4.34.1")
ap.add_argument("--project", type=Path, default=root.parent, help="Selberg lean/ directory")
ap.add_argument("--cached-statement", action="store_true",
                help="use an already built Challenge.olean on a trusted machine")
args = ap.parse_args()
local = args.project.resolve()
ml = args.mathlib.resolve()
binpath = args.bin.resolve()
tmp = root / "tmp"
tmp.mkdir(exist_ok=True)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def require(ok, message):
    if not ok:
        raise RuntimeError(message)
def run(*cmd):
    print(">", " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, env=env, cwd=root, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    txt = proc.stdout.decode("utf-8", errors="replace").strip()
    if cmd[-1] == "Challenge.lean" and not proc.returncode:
        (tmp / "statement.log").write_text(txt + "\n", encoding="utf-8")
        print("Statement file built. Its proof placeholders are expected.")
    elif txt:
        print(txt, flush=True)
    proc.check_returncode()
    return txt
paths = [root, local/"tmp"/"proof-check"]
packs = [ml] + sorted(p for p in (ml/".lake"/"packages").iterdir() if p.is_dir())
paths += [p/".lake"/"build"/"lib"/"lean" for p in packs]
env = dict(os.environ, TEMP=str(tmp), TMP=str(tmp), TMPDIR=str(tmp),
           PATH=str(binpath)+os.pathsep+os.environ["PATH"],
           LEAN_PATH=os.pathsep.join(map(str,paths)), LEAN_NUM_THREADS="6")
require("version 4.34.1," in run("lean","--version"), "Lean version mismatch")
require((ml/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.34.1",
        "Mathlib version mismatch")
require(sha(root/"Challenge.lean")==HASH, "Statement file mismatch")
print("Challenge.lean SHA-256", HASH, flush=True)
record_file = local/"tmp"/"verification.json"
if not record_file.is_file():
    record_file = local/"verification.json"
records = json.loads(record_file.read_text(encoding="utf-8"))
require("SelbergResults" in records and "Audit" in records, "Missing local build records")
for m, rec in records.items():
    require(sha(local/(m+".lean"))==rec["sha"], "Source mismatch for "+m)
    require(sha(paths[1]/(m+".olean"))==rec["object"], "Object mismatch for "+m)
    if m!="Audit":
        require(rec["object"]==rec.get("replayed"), "Missing replay for "+m)
print("Verified local source and object hashes against replay records for",
      len(records)-1, "proof modules and the audit file.", flush=True)
if args.cached_statement:
    require((root/"Challenge.olean").is_file(), "No cached Challenge.olean")
    print("Using existing local statement object. Rebuild without --cached-statement to reproduce.")
else:
    run("lean","-o","Challenge.olean","Challenge.lean")
print("Challenge.olean SHA-256",sha(root/"Challenge.olean"),flush=True)
for m in ("SelbergLink", "StatementCheck"):
    print(m+".lean SHA-256",sha(root/(m+".lean")),flush=True)
    out=run("lean","-DwarningAsError=true","-o",m+".olean",m+".lean")
    if m=="SelbergLink":
        require("All 12 transfer lemmas" in out and "sorryAx" not in out,
                "Transfer audit did not pass")
    else:
        require("Exact check passed" in out, "Missing exact comparison")
    obj=sha(root/(m+".olean"))
    replay=run("leanchecker","--verbose",m)
    require(re.findall(r"(?m)^replaying (\w+)\s*$",replay)==[m], "Unexpected replay")
    require(sha(root/(m+".olean"))==obj,"Changed object during replay")
    print("Kernel replay confirmed",m,obj)
print("PASS for 12 transfer lemmas and exact type comparison. StatementCheck uses the challenge types with their reported placeholders. No upstream solution was executed.")
