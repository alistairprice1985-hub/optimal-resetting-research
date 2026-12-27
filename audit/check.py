"""Validate recorded build inputs. This is a consistency check. Use verify.py to recompile."""
import hashlib,re,csv,ast
from pathlib import Path
if not __debug__: raise SystemExit("Enable Python assertions.")
audit=Path(__file__).resolve().parent
root=audit.parent
log=(root/"checks.txt").read_text(encoding='utf8')
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
catalog={}
for line in (root/"SHA256SUMS.txt").read_text().splitlines():
    h,name=line.split("  ",1)
    assert name not in catalog and not Path(name).is_absolute()
    assert ".." not in Path(name).parts and digest(root/name)==h,name
    catalog[name]=h
print(len(catalog),"file digests match")
for name in catalog:
    if name.endswith(".md"):
        for link in re.findall(r"\]\(([^)\n]+)\)",(root/name).read_text(encoding='utf8')):
            link=link.split("#")[0]
            if link and ":" not in link:
                p=((root/name).parent/link).resolve()
                assert p.is_relative_to(root) and p.exists(),(name,link)
                if p.is_file():assert p.relative_to(root).as_posix() in catalog,link
files = sum([list((root/d).glob("*.lean")) for d in ('restart','trees','junction/formal','switches/formal')],[])
digests=hashlib.sha256()
for f in sorted(files):
    digests.update(f.relative_to(root).as_posix().encode()+b"\0"+f.read_bytes()+b"\0")
    assert not re.search(rb"\b(sorry|admit|native_decide|axiom)\b", f.read_bytes())
assert log.startswith('Lean sources SHA256 '+digests.hexdigest()+'\n')
assert f'Lean modules checked {len(files)}\n' in log
passed=re.findall(r'^PASS (\w+)\b',log.split('Lean modules checked ')[0],re.M)
assert sorted(passed)==sorted(f.stem for f in files)
spec=re.findall(r'^REAL (\w+) ([a-f0-9]{64})\b',log,re.M)
for name,sha in spec:
    p=root/"real"/(name+".lean")
    assert hashlib.sha256(p.read_bytes()).hexdigest()==sha
    assert not re.search(rb"\b(sorry|admit|native_decide|axiom)\b", p.read_bytes())
actual=sorted(p.stem for p in (root/"real").glob('*.lean'))
assert sorted(p[0] for p in spec)==actual, set(actual)-set(p[0] for p in spec)
deps=re.findall(r"depends on axioms: \[([^\]]*)\]",log)
for d in deps:assert set(d.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
assert not re.search(r'Traceback|^error:|sorryAx|declaration uses .sorry.|/workspace|/home/|/tmp/',log,re.M)
print('Verified',len(passed),'modules',len(spec),'real',len(deps),'axiom reports',digests.hexdigest())


src={p.stem:p for p in files+list((root/"real").glob("*.lean"))}
assert (len(files),len(actual),len(src),len(deps))==(1865,259,2124,2469)
assert {p.relative_to(root).as_posix() for p in src.values()}=={s for s in catalog if s.endswith(".lean")}
records=list(csv.DictReader((audit/"objects.tsv").read_text().splitlines(),delimiter="\t"))
objects={o["module"]:o for o in records}
assert len(records)==len(src) and objects.keys()==src.keys()
assert sum(o["provenance"]=="inherited" for o in records)==1569
assert sum(o["provenance"]=="rechecked" for o in records)==555
imports=lambda p:set(re.findall(r"^\s*import (\w+)",p.read_text(encoding='utf8'),re.M))
for name,p in src.items():
    assert digest(p)==objects[name]["source_sha256"],name
    assert not imports(p)-src.keys()-{"Std","Mathlib"},name
seen=set()
queue=list(imports(audit/"ReviewWhole.lean.in"))
while queue:
    name=queue.pop()
    if name in seen:continue
    seen.add(name)
    queue.extend(imports(src[name]) & src.keys())
inputs={Path(p).stem:h for h,p in (
    line.split() for line in (audit/"replay-inputs.txt").read_text().splitlines())}
assert inputs.keys()==seen and len(seen)==2121
fresh=(audit/"fresh-2121.txt").read_text()
assert "replaying ReviewWhole with --fresh" in fresh and fresh.endswith("exit 0\n")
assert not re.search(r"sorryAx|^error:|panic|failed",fresh,re.M|re.I)
assert all(objects[n]["object_sha256"]==h for n,h in inputs.items())
supp=re.findall(r"^Passed (\w+)$",(audit/"supplement.txt").read_text(),re.M)
assert len(supp)==3 and set(supp)==src.keys()-seen
for file,count,thms,decls in [("core.txt",1865,40107,47247),("all.txt",2124,41724,49341)]:
    text=(audit/file).read_text()
    assert f"Loaded {count} project modules\n" in text
    assert f"Theorems roots {thms}," in text
    assert f"All constants roots {decls}," in text
    assert text.count("axiom union #[Classical.choice, propext, Quot.sound]")==2
jobs=[ast.literal_eval(node.value) for node in ast.walk(ast.parse((root/"verify.py").read_text()))
      if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="tasks" for t in node.targets)]
assert len(jobs)==1 and len(jobs[0])==23
for task in jobs[0]:
    assert task in catalog and "\n"+task+"\n" in log
print("Recorded checks cover 23 Python tasks and all 49,341 project declarations.")
print("Run verify.py for a new proof check. See real/README.md to include Mathlib.")

