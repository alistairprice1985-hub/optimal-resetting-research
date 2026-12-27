"""Rebuild the proofs using Lean 4.28.0 and a prepared Mathlib."""
from pathlib import Path
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import re
import shutil
import os
import tempfile
import subprocess
import argparse

here = Path(__file__).resolve().parent
sources = here / "lean"

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def checked(cwd, env, *argv):
    cp = subprocess.run(argv, cwd=cwd, env=env, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = cp.stdout
    if cp.returncode != 0 or re.search(r"sorryAx|declaration uses .sorry.|^error:|^panic",text,re.M):
        raise RuntimeError("Lean failed on " + str(argv[-1]) + "\n" + text)
    for names in re.findall(r"depends on axioms: \[([^\]]+)\]",text):
        if set(names.split(", ")) - {"propext","Classical.choice","Quot.sound"}:
            raise RuntimeError(text)
    return text

def execute(work, lean, paths, reuse):
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join([str(work)] + paths)
    env['PATH'] = str(lean.parent) + os.pathsep + env['PATH']
    version = checked(work, env, str(lean), "--version").strip()
    if 'version 4.28.0' not in version:
        raise RuntimeError(version)
    print(version, flush=True)
    files = {p.stem:p for p in sorted(sources.glob("*.lean"))}
    deps = {}
    outputs = {}
    for key, src in files.items():
        raw = src.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b",raw):
            raise RuntimeError("Check forbidden shortcut in " + key)
        imports = re.findall(r"^import\s+([\w.]+)",raw,re.M)
        deps[key] = sorted(x for x in imports if not x.startswith("Mathlib."))
        if set(deps[key]) - files.keys():
            raise RuntimeError("Unresolved project import in " + key)
    if not files:
        raise RuntimeError("No Lean files")
    counts = 0
    for key in TopologicalSorter(deps).static_order():
        src = files[key]
        dst = work / (key+".lean")
        obj = work / (key+".olean")
        record = work / (key+".json")
        inputs = {"source":digest(src),"dependencies":{x:outputs[x] for x in deps[key]}}
        old = json.loads(record.read_text()) if record.is_file() and reuse else None
        if old and old['inputs'] == inputs and dst.is_file() and digest(dst)==inputs["source"] and obj.is_file() and digest(obj)==old["object"]:
            log = old["log"]
        else:
            shutil.copyfile(src,dst)
            log = checked(work,env,str(lean),"-j","1","-o",obj.name,dst.name)
            assert digest(src)==digest(dst)==inputs['source']
            record.write_text(json.dumps(dict(inputs=inputs,object=digest(obj),log=log)))
        outputs[key] = digest(obj)
        print("OK",key,inputs["source"],outputs[key],flush=True)
        for line in log.splitlines():
            if 'depends on axioms:' in line or 'does not depend on any axioms' in line:
                counts+=1
                print(line)
    print("Loaded",len(files),"sources with",counts,"individual reports",flush=True)
    root = sorted(set(files) - {d for s in deps.values() for d in s})
    include = "".join("import "+s+"\n" for s in root)
    (work/"ProofModules.txt").write_text("\n".join(files)+"\n")
    (work/"AuditWhole.lean").write_text(include+(here/"audit/CheckAxioms.lean.in").read_text())
    print(checked(work,env,str(lean),"-j","1","-o","AuditWhole.olean","AuditWhole.lean"),end="",flush=True)
    if os.getenv('LEAN_REPLAY')=='1':
        (work/"ReplayWhole.lean").write_text(include)
        checked(work,env,str(lean),"-j","1","-o","ReplayWhole.olean","ReplayWhole.lean")
        print(checked(work,env,str(lean.parent/"leanchecker"),"--fresh","--verbose","ReplayWhole"),flush=True)
        print("Replay passed")
    print("PASS",len(files),"project modules")

if __name__ == '__main__':
    if not __debug__: raise SystemExit("Python assertions must be enabled")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--work',type=Path,help='Persist a new isolated build here')
    cli.add_argument('--reuse',action='store_true',help='Use a previous build with unchanged external dependencies')
    args=cli.parse_args()
    lean=Path(shutil.which(os.getenv("LEAN","lean")) or "lean").resolve()
    math=Path(os.environ['MATHLIB_DIR']).resolve()
    lib=math/'.lake/build/lib/lean'
    assert lib.is_dir()
    paths=[str(p.resolve()) for p in map(Path,filter(None,os.environ.get('EXTRA_MATHLIB_PATH','').split(os.pathsep)))]
    paths+=[str(lib)]+[str(p) for p in sorted((math/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    if args.work:
        args.work.mkdir(parents=True,exist_ok=args.reuse)
        execute(args.work.resolve(),lean,paths,args.reuse)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            execute(Path(tmp),lean,paths,False)
