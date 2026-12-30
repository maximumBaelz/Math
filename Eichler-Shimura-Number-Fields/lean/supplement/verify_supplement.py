"""Build the supplementary modules after a statement run of ../verify.py."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess
mods = ['RosatiTypeCheck01','ESFromGlnStatements','ESLocalDegreeOne','ESGlobalOfLocal','SupplementAudit']
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def check(ok, label):
    if not ok:
        raise RuntimeError(label)
here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--statement', type=Path, required=True)
p.add_argument('--out', type=Path, required=True)
p.add_argument('--mathlib', type=Path, required=True)
p.add_argument('--bin', type=Path)
a = p.parse_args()
base, out, ml = [x.resolve() for x in (a.statement, a.out, a.mathlib)]
check((base/'mode.txt').read_text().splitlines()[0] == 'statement','Expected a statement run')
check((base/'Challenge.olean').is_file(), 'Missing Challenge object')
check((ml/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.34.1','Wrong Mathlib')
for f in here.parent.glob('*.lean'):
    row = json.loads((base/(f.stem+'.json')).read_text())
    check(row['exit'] == 0 and row['mode'] == 'statement' and row['source'] == sha(f) == sha(base/f.name)
          and row['object'] == sha(base/(f.stem+'.olean')) and row['log'] == sha(base/(f.stem+'.log')), f.name)
lean = str(a.bin.resolve()/('lean.exe' if os.name=='nt' else 'lean')) if a.bin else 'lean'
out.mkdir(parents=True,exist_ok=False)
tmp=out/'tmp'
tmp.mkdir()
paths=[out,base]+[x/'.lake'/'build'/'lib'/'lean' for x in [ml]+sorted((ml/'.lake'/'packages').iterdir())]
env=dict(os.environ, TEMP=str(tmp), TMP=str(tmp), TMPDIR=str(tmp), LEAN_NUM_THREADS='2',
         LEAN_PATH=os.pathsep.join(str(d) for d in paths if d.is_dir()))
ver=subprocess.check_output([lean,'--version'],cwd=out,env=env,text=True).strip()
check('version 4.34.1,' in ver and ver == (base/'mode.txt').read_text().splitlines()[1], 'Wrong Lean')
meta=dict(lean=ver,mode='statement supplement',statement_object=sha(base/'Challenge.olean'),files=[])
for m in mods:
    src, obj, log=(out/(m+suf) for suf in ['.lean','.olean','.log'])
    src.write_bytes((here/src.name).read_bytes())
    check(not re.search(r"(?m)^\s*(?:private |protected )?(?:axiom|opaque|unsafe)\b|(?<!\w)(?:sorry|admit|native_decide)\b",src.read_text(encoding='utf-8-sig')),m)
    with log.open('xb') as w:
        r=subprocess.run([lean,'-j2','-o',obj.name,src.name],cwd=out,env=env,stdout=w,stderr=subprocess.STDOUT)
    txt=log.read_text(encoding='utf8')
    print(m, r.returncode, txt,flush=True)
    check(r.returncode == 0 and obj.exists() and "declaration uses 'sorry'" not in txt,m)
    meta['files'].append(dict(module=m,exit=r.returncode,source=sha(src),object=sha(obj),log=sha(log)))
totals = list(map(int, re.search(r'(?m)^TOTAL (\d+) (\d+) (\d+) (\d+)',txt).groups()))
check(totals[0] == len(mods)-1,'Missing modules')
meta['summary']=dict(zip(['modules','declarations','theorems_including_auxiliary','theorems_inheriting_sorryAx'],totals))
(out/'supplement.json').write_text(json.dumps(meta,indent=2)+'\n',encoding='utf8')
print('ALL PASSED',len(mods),'files in statement supplement')
