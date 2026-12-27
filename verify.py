"""Recompile in isolation. Set MATHLIB_DIR for the optional real specializations."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from pathlib import Path
import os, sys, tempfile, shutil, re, subprocess, hashlib

root = Path(__file__).resolve().parent
lean = shutil.which(os.getenv("LEAN","lean"))
if not lean or not __debug__ or os.getenv("PYTHONOPTIMIZE"):
    raise SystemExit("Use Lean 4.28 on PATH (or set LEAN) and enable Python assertions.")

def execute(cwd, args, env=None):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, env=env, timeout=1800)
    output = p.stdout + p.stderr
    if p.returncode or "sorryAx" in output or "declaration uses 'sorry'" in output:
        raise RuntimeError(f"{args} failed\n{output}")
    return output

def verify(tmp):
    files = list(root.glob("restart/*.lean")) + list(root.glob("trees/*.lean")) + list(root.glob("junction/formal/*.lean"))
    files.sort()
    if len(files) != len({f.stem for f in files}):
        raise ValueError("Duplicate Lean module name")
    graph = TopologicalSorter()
    digests = hashlib.sha256()
    for f in files:
        code = f.read_text()
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b", code):
            raise ValueError(f"Review non-kernel proof or axiom in {f}")
        (tmp/f.name).write_text(code)
        digests.update(f.relative_to(root).as_posix().encode()+b"\0"+code.encode()+b"\0")
        imports = re.findall(r"^import (\w+)",code,re.M)
        graph.add(f.stem,*(m for m in imports if m!="Std"))
    print("Lean sources SHA256",digests.hexdigest(),flush=True)
    graph.prepare()
    names = set(f.stem for f in files)
    missing = sorted(set(m for f in files for m in re.findall(r"^import (\w+)",f.read_text(),re.M)) - names - {"Std"})
    if missing:
        raise RuntimeError(f"Missing source modules: {missing}")
    print(execute(tmp,[lean,"--version"]).strip(),flush=True)
    def compile_module(name):
        output = execute(tmp,[lean,"-j","2","-o",name+".olean",name+".lean"],
                         {**os.environ,"LEAN_PATH":str(tmp)})
        for deps in re.findall(r"depends on axioms: \[([^\]]*)\]",output):
            if set(deps.split(", ")) - {"propext","Classical.choice","Quot.sound"}:
                raise ValueError(output)
        return name,output
    running = set()
    with ThreadPoolExecutor(int(os.getenv("PROOF_JOBS","3"))) as workers:
        while graph.is_active():
            running.update(workers.submit(compile_module,n) for n in sorted(graph.get_ready()))
            done, running = wait(running, return_when=FIRST_COMPLETED)
            for result in done:
                name,output = result.result()
                print(("PASS "+name+" "+output.strip()).rstrip(),flush=True)
                graph.done(name)
    print("Lean modules checked",len(files),flush=True)
    if os.getenv("MATHLIB_DIR"):
        lib = Path(os.environ["MATHLIB_DIR"]).resolve()
        paths = [tmp, lib/".lake/build/lib/lean"]
        paths.extend(sorted(lib.glob(".lake/packages/*/.lake/build/lib/lean")))
        if not (paths[1]/"Mathlib/Data/Real/Archimedean.olean").is_file():
            raise ValueError("Build Mathlib.Data.Real.Archimedean first, see real/README.md")
        for name in ("Realize", "Applications"):
            path = root/"real"/(name+".lean")
            src = path.read_bytes()
            if re.search(rb"\b(sorry|admit|native_decide|axiom)\b",src):
                raise ValueError(path)
            (tmp/path.name).write_bytes(src)
            output = execute(tmp,[lean,"-j","2","-o",name+".olean",name+".lean"],
                             {**os.environ,"LEAN_PATH":os.pathsep.join(map(str,paths))})
            for deps in re.findall(r"depends on axioms: \[([^\]]*)\]",output):
                if set(deps.split(", ")) - {"propext","Classical.choice","Quot.sound"}:
                    raise ValueError(output)
            print("REAL",name,hashlib.sha256(src).hexdigest(),output.strip(),flush=True)

if __name__ == "__main__":
    tasks = ["restart/check_phases.py","restart/check_interpolation.py","extensions/stress.py","restart/check_endpoints.py",
             "interval/examples.py", "junction/constant.py", "junction/residue.py", "junction/threshold_certificate.py", "junction/first_check.py", "extensions/design.py", "switches/test.py"]
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(1) as worker:
        proof = worker.submit(verify,Path(d))
        checks = [(task,execute(root,[sys.executable,task])) for task in tasks]
        proof.result()
        for path, report in checks:
            print(path,report.strip(),sep="\n")
