"""Repeat the local checks with pre-built Lean and Mathlib. No network access."""
import argparse
from pathlib import Path
import hashlib, os, re, subprocess, time

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--bin", type=Path, required=True)
parser.add_argument("--mathlib", type=Path, required=True)
parser.add_argument("--replay", action="store_true", help="Additionally replay just the local proof modules with leanchecker")
parser.add_argument('--resume', action='store_true')
parser.add_argument('--targets', nargs='+')
parser.add_argument("--jobs",type=int,default=2)
args = parser.parse_args()
import sys
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
if not __debug__: raise RuntimeError("Python assertions must stay enabled")
binpath, mathlib = args.bin.resolve(), args.mathlib.resolve()
tmp = ROOT / "tmp"
tmp.mkdir(exist_ok=True)
if (mathlib / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.34.1":
    raise SystemExit("Requires Mathlib v4.34.1")
dep = mathlib / ".lake" / "packages"
roots = [mathlib] + sorted(d for d in dep.iterdir() if d.is_dir())
paths = [str(d / ".lake" / "build" / "lib" / "lean") for d in roots]
env = dict(os.environ, TEMP=str(tmp), TMP=str(tmp), TMPDIR=str(tmp),
           PATH=str(binpath) + os.pathsep + os.environ.get("PATH", ""), LEAN_NUM_THREADS="2")
start = time.monotonic()
def run(argv):
    t = time.monotonic()
    result = subprocess.run(argv, env=env, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    txt = result.stdout.decode("utf-8", errors="replace").strip()
    if txt:
        print(txt, flush=True)
    print(f"  exit {result.returncode}, {time.monotonic()-t:.2f} s", flush=True)
    result.check_returncode()
    return txt


import json
out = tmp / 'proof-check'
out.mkdir(exist_ok=True)
env['LEAN_PATH']=os.pathsep.join([str(out)]+paths)
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
version = run(['lean','--version'])
assert 'version 4.34.1,' in version
files = {f.stem:f for f in sorted(ROOT.glob('*.lean'))}
targets = args.targets or sorted(set(files)-{'Audit'})+['Audit']
order = {}
def visit(m):
    if m in order: return
    code = files[m].read_text(encoding='utf-8-sig')
    if re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe)\b',code):
        raise ValueError('Unexpected marker in '+m)
    deps = []
    for d in re.findall(r'(?m)^(?:public )?import\s+([^\s]+)',code):
        if d.startswith(('Mathlib.','Lean.')): continue
        if d not in files: raise ValueError('Unknown import '+d+' in '+m)
        deps.append(d)
        visit(d)
    order[m] = deps
for m in targets: visit(m)
if not args.targets:
    assert set(order["Audit"]) == set(files) - {"Audit"}, "Audit must import every proof module"
print(f'Checking {len(order)} modules under {out}')
from concurrent.futures import ThreadPoolExecutor
records=out/'records'
records.mkdir(exist_ok=True)
def check(m):
    deps=order[m]
    obj=out/(m+'.olean')
    rec=dict(lean=version, sha=sha(files[m]), deps={d:tasks[d].result()['id'] for d in deps})
    rec['id']=hashlib.sha256(json.dumps(rec,sort_keys=True).encode()).hexdigest()
    state=records/(m+'.json')
    old=json.loads(state.read_text()) if state.is_file() and args.resume else {}
    print(m, rec['sha'],flush=True)
    if old.get('id')==rec['id'] and obj.exists() and sha(obj)==old['object'] and m!='Audit':
        print('verified cache',m,flush=True)
        rec=old
    else:
        log=run(['lean','-DwarningAsError=true','-o',str(obj),files[m].name])
        rec['object']=sha(obj)
        if m=='Audit': assert 'All local proofs checked' in log
    assert rec['sha']==sha(files[m])
    if rec is not old: state.write_text(json.dumps(rec,indent=2))
    return rec

def replay(m):
    obj=out/(m+'.olean')
    rec=tasks[m].result()
    if rec.get('replayed')!=rec['object']:
        log=run(['leanchecker','--verbose',m])
        assert re.findall(r'(?m)^replaying (\w+)\s*$',log)==[m]
        assert sha(obj)==rec['object']
        rec['replayed']=rec['object']
        (records/(m+'.json')).write_text(json.dumps(rec,indent=2))
    print('replay confirmed',m,flush=True)

tasks={}
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    depth={}
    for m in order: depth[m]=1+max((depth[d] for d in order[m]),default=0)
    for m in sorted(order,key=depth.get): tasks[m]=pool.submit(check,m)
    results={m:t.result() for m,t in tasks.items()}
    print(f'Compilation PASS after {time.monotonic()-start:.2f}s',flush=True)
    if args.replay:
        list(pool.map(replay,[m for m in order if m!='Audit']))
        print('Kernel replay PASS',len(set(tasks)-{'Audit'}),'local modules')
for m,rec in results.items():
    assert rec['sha']==sha(files[m]) and rec['object']==sha(out/(m+'.olean'))
if not args.targets:
    if args.replay:
        assert all(rec.get("replayed")==rec["object"] for m,rec in results.items() if m!="Audit")
    (tmp/"verification.json").write_text(json.dumps(results,indent=2,sort_keys=True)+"\n",encoding="utf-8")
print(f'Done after {time.monotonic()-start:.2f}s')

