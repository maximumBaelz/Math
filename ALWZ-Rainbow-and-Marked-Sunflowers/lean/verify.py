"""Check the statements and archived records. This script does not invoke Lean."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent / "verification"
ROOT = HERE.parent
NAME = "OAI.Combinatorics.Sunflower.erdosRadoSunflower"
RECEIPT = "128410b47bb65993e0b16a96fb33bf11df75629df76cfa451cd66c28e2cac27f"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def compact(t):
    return " ".join(t.split())


def read(name):
    return (ROOT / name).read_text(encoding="utf-8-sig")


def between(text, start, end):
    check(text.count(start) == 1, f"Expected one occurrence of {start}")
    rest = text.split(start, 1)[1]
    check(end in rest, f"End delimiter missing: {end}")
    return rest.split(end, 1)[0].strip()


raw = (HERE / "receipt.json").read_bytes()
check(hashlib.sha256(raw).hexdigest() == RECEIPT, "Unexpected receipt")
record = json.loads(raw)
check(record["repo"] == "openai/math" and record["verdict"] == "ACCEPTED", "Wrong record")
check(record["commit_sha"] == "3344da59991ed94f9ba711217b29c1d760badfa6", "Wrong upstream commit")
r = record["summary"]
check(not any(r[k] for k in ("sorry", "axioms", "native", "missing", "build_errors")), "Receipt findings")
check(r["toolchain"] == read("lean-toolchain").strip() == "leanprover/lean4:v4.34.1", "Toolchain mismatch")
pins = {p["name"]: p["rev"] for p in json.loads(read("lake-manifest.json"))["packages"]}
check(pins["mathlib"] == r["mathlib"] == MATHLIB, "Mathlib mismatch")
interface = read("ALWZ/Interface.lean")
typed = between(interface, "def ReceiptType.{u_1} : Prop :=", "def SourceType.")
check(compact(typed) == compact(r["statements"][NAME]), "Receipt transcription changed")
print("PASS  Archived upstream statement, version pins and record digest")

fixed = ROOT / "upstream/lean/OAI/Combinatorics/Sunflower/FixedBase.lean"
if fixed.exists():
    orig = fixed.read_text(encoding="utf-8")
    decl = between(orig, "theorem erdosRadoSunflower ", " := by")
    intro = "(r : ℕ) (hr : 3 ≤ r) :"
    check(decl.startswith(intro), "Upstream theorem binders changed")
    expected = "∀ (r : ℕ), 3 ≤ r →" + decl[len(intro):]
    actual = between(interface, "def SourceType.{u} : Prop :=", "theorem types_agree")
    check(compact(actual) == compact(expected), "Source transcription changed")
    print("PASS  Source type matches FixedBase.lean after binder conversion")
else:
    print("SKIP  Optional upstream sources have not been prepared")

red = read("verification/reduction.log")
check("Build completed successfully" in red, "No successful Lake output")
standard = {"propext", "Classical.choice", "Quot.sound"}
required = {"count51", "count52", "thresholds", "both_of_exact", "iff51",
            "iff52", "experiments_iff", "types_agree", "via_upstream"}
entries = re.findall(r"'ALWZ\.(\w+)' depends on axioms: \[([^\]]*)\]", red)
check({n for n, _ in entries} == required, "Unexpected theorem list")
for name, axioms in entries:
    check(set(axioms.split(", ")) == standard, f"Axiom mismatch for {name}")
print("PASS  Nine theorem dependency reports in the reduction log")
modules = {"ALWZ"} | {"ALWZ." + f.stem for f in (ROOT/"ALWZ").glob("*.lean")}
replay = read("verification/replay.log")
check(replay.strip().endswith("PASS"), "Missing module replay result")
check(set(re.findall(r"^replaying (\S+)", replay, re.M)) == modules, "Module list mismatch")
fresh = read("verification/fresh.log")
check("replaying ALWZ with --fresh" in fresh and fresh.strip().endswith("PASS"),
      "Missing fresh-environment replay result")
print(f"PASS  Replay records for {len(modules)} modules and the fresh environment")

audit = read("verification/formulas.log")
links = re.findall(r"^PASS ALWZ\.(\w+)  required direct references", audit, re.M)
check(set(links) == {"via_upstream", "both_of_exact", "thresholds", "iff51", "iff52"}
      and len(links) == 5 and "PASS both event and probability formulas" in audit,
      "Missing statement or proof audit records")
print("PASS  Recorded formula checks and five proof dependency checks")
print("These checks inspect recorded evidence. Rebuild Main to run the combined proof.")
