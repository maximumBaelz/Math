"""Run the ES companion with Python 3.10+ and prebuilt Mathlib. No downloads."""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading
import time

PIN = "2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474"
CH = "7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d"
OBJ = "3e38535ad201e1ef0c92151ac74523c4b5a79d5b12360696ffdaa670a9a7c2c4"
ROOT = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--out", type=Path, required=True)
p.add_argument("--resume", action="store_true", help="Only reuse immutable, hash-checked local builds")
p.add_argument("--bin", type=Path)
p.add_argument("--mathlib", type=Path)
p.add_argument("--jobs", type=int, default=2)
p.add_argument("--workers", type=int, default=2)
choice = p.add_mutually_exclusive_group(required=True)
choice.add_argument("--challenge", type=Path, help="Path to pinned public statement source")
choice.add_argument("--math-only", action="store_true", help="Only build modules independent of Challenge")
choice.add_argument("--full", action="store_true", help="From already built pinned gln via lake env python")
p.add_argument("--prebuilt", action="store_true", help="Use the pinned, adjacent Windows statement object")
a = p.parse_args()
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf8")
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def require(ok,s):
    if not ok:
        raise RuntimeError(s)
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=a.resume)
tmp = out/"tmp"
tmp.mkdir(exist_ok=a.resume)
env = dict(os.environ, TEMP=str(tmp), TMPDIR=str(tmp), TMP=str(tmp), LEAN_NUM_THREADS=str(a.jobs))
lean = "lean"
if a.bin:
    env["PATH"] = str(a.bin.resolve()) + os.pathsep + env["PATH"]
    lean = str(a.bin.resolve()/("lean.exe" if os.name=="nt" else "lean"))
mode = "full" if a.full else "mathlib" if a.math_only else "statement"
dirs = [str(out)]
guard = threading.Lock()
def log(s):
    with guard:
        print(s,flush=True)
        with (out/"build.log").open("a",encoding="utf8") as lf:
            print(s,file=lf)
def install(f,content):
    if f.exists():
        require(a.resume and f.read_bytes() == content, "Changed file, choose fresh output: "+f.name)
    else:
        with f.open("xb") as w:
            w.write(content)
if a.full:
    require(subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==PIN,"Unexpected commit")
    require(sha(Path("Challenge.lean"))==CH,"Unexpected statement")
    require(bool(env.get("LEAN_PATH")),"Use lake env")
    dirs += [str(Path(x).resolve()) for x in env["LEAN_PATH"].split(os.pathsep) if x]
else:
    require(a.mathlib,"Use --mathlib with a built Mathlib v4.34.1")
    ml=a.mathlib.resolve()
    require((ml/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.34.1","Wrong Mathlib")
    for x in [ml]+sorted((ml/".lake"/"packages").iterdir()):
        root=x/".lake"/"build"/"lib"/"lean"
        if root.is_dir():
            dirs.append(str(root))
env["LEAN_PATH"]=os.pathsep.join(dirs)
v=subprocess.check_output([lean,"--version"],cwd=out,env=env,text=True).strip()
require("version 4.34.1," in v,"Wrong Lean")
log(v+" | "+mode+" | upstream "+PIN)
install(out/"mode.txt",(mode+"\n"+v+"\n"+str(a.prebuilt)).encode())
inputs={x.stem:x for x in ROOT.glob("*.lean")}
if a.challenge:
    src=a.challenge.resolve()
    require(sha(src)==CH,"Wrong Challenge.lean")
    if a.prebuilt:
        obj=src.with_suffix(".olean")
        require(sha(obj)==OBJ,"Wrong statement binary. Omit --prebuilt to rebuild it.")
        install(out/"Challenge.olean",obj.read_bytes())
        log("Reused Challenge.olean "+OBJ+" with source "+CH)
    else:
        inputs["Challenge"]=src
else:
    inputs.pop("StatementAudit",None)
deps={}
for k,s in sorted(inputs.items()):
    text=s.read_text(encoding="utf-8-sig")
    deps[k]=set(re.findall(r"^import\s+([A-Za-z0-9_]+)",text,re.M))-{"Mathlib","Lean","Std","Init"}
    if k=="Challenge":
        deps[k]=set()
    if k!="Challenge":
        require(not re.search(r"(?m)^\s*(?:private |protected )?(?:axiom|opaque|unsafe)\b|(?<!\w)(?:sorry|admit|native_decide)\b",text), "Check forbidden construct: "+k)
skip={"Challenge"} if a.math_only else set()
while True:
    new=skip|{k for k,d in deps.items() if d&skip}
    if new==skip: break
    skip=new
for k in skip: deps.pop(k,None)
for name in deps:
    data=inputs[name].read_bytes()
    if a.full: data=data.replace(b"import Challenge\n",b"import Results.All\n").replace(b"import Challenge\r\n",b"import Results.All\r\n")
    install(out/(name+".lean"),data)
def build(k):
    f=out/(k+".lean")
    obj=f.with_suffix(".olean")
    rec=f.with_suffix(".json")
    lf=f.with_suffix(".log")
    s=sha(f)
    if rec.exists():
        row=json.loads(rec.read_text(encoding="utf8"))
        require(a.resume and row["source"]==s and row["object"]==sha(obj) and row["log"]==sha(lf),"Stale: "+k)
        return "cached"
    require(not obj.exists() and not lf.exists(),"Use a fresh output directory: "+k)
    start=time.perf_counter()
    cmd=[lean,"-j"+str(a.jobs),"-o",obj.name,f.name]
    log("RUN "+k+" "+s)
    with lf.open("xb") as sink:
        r=subprocess.run(cmd,cwd=out,env=env,stdout=sink,stderr=subprocess.STDOUT)
    require(r.returncode==0 and obj.exists(),"Lean failed: "+str(lf))
    txt=lf.read_text(encoding="utf8",errors="replace")
    require(k=="Challenge" or "declaration uses 'sorry'" not in txt,"Hole: "+k)
    sec=round(time.perf_counter()-start,2)
    row=dict(module=k,mode=mode,source=s,object=sha(obj),log=sha(lf),seconds=sec,exit=r.returncode)
    install(rec,(json.dumps(row,indent=2)+"\n").encode())
    log("PASS "+k+" "+str(sec)+"s")
    return "ok"
depth={}
def depheight(k):
    if k not in depth:
        depth[k]=1+max([depheight(t) for t in deps[k] if t in deps] or [0])
    return depth[k]
for k in deps: depheight(k)
demand={k:sum(k in d for d in deps.values()) for k in deps}
pending=set(deps)
done={"Challenge"} if "Challenge" not in pending else set()
running={}
with cf.ThreadPoolExecutor(max_workers=a.workers) as pool:
    while pending or running:
        for k in sorted(pending,key=lambda x:(not (out/(x+".json")).exists(),-demand[x],depth[x],x)):
            if len(running)>=a.workers: break
            if deps[k]<=done:
                pending.remove(k)
                running[pool.submit(build,k)]=k
        require(running,"Missing import(s): "+str({k:deps[k]-done for k in pending}))
        for fut in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
            fut.result()
            done.add(running.pop(fut))
log("ALL PASSED "+str(len(deps))+" Lean files in mode "+mode)
