"""Build in isolation. Only the Lean standard library and Python/SymPy are needed."""
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path
import os, sys, tempfile, shutil, re, subprocess

root = Path(__file__).resolve().parent
lean = shutil.which(os.getenv("LEAN","lean"))
if not lean or not __debug__ or os.getenv("PYTHONOPTIMIZE"):
    raise SystemExit("Use Lean 4.28 on PATH (or set LEAN) and enable Python assertions.")

def execute(cwd, args, env=None):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, env=env, timeout=600)
    output = p.stdout + p.stderr
    if p.returncode or "sorryAx" in output or "declaration uses 'sorry'" in output:
        raise RuntimeError(f"{args} failed\n{output}")
    return output

def verify(tmp):
    files = list(root.glob("restart/*.lean")) + list(root.glob("trees/*.lean"))
    graph = TopologicalSorter()
    for f in files:
        code = f.read_text()
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b", code):
            raise ValueError(f"Review non-kernel proof or axiom in {f}")
        shutil.copy(f,tmp)
        imports = re.findall(r"^import (\w+)",code,re.M)
        graph.add(f.stem,*(m for m in imports if m!="Std"))
    graph.prepare()
    print(execute(tmp,[lean,"--version"]).strip(),flush=True)
    def compile_module(name):
        output = execute(tmp,[lean,"-j","2","-o",name+".olean",name+".lean"],
                         {**os.environ,"LEAN_PATH":str(tmp)})
        for deps in re.findall(r"depends on axioms: \[([^\]]*)\]",output):
            if set(deps.split(", ")) - {"propext","Classical.choice","Quot.sound"}:
                raise ValueError(output)
        return name,output
    with ThreadPoolExecutor(3) as workers:
        while graph.is_active():
            for name,output in workers.map(compile_module,sorted(graph.get_ready())):
                print(("PASS "+name+" "+output.strip()).rstrip(),flush=True)
                graph.done(name)
    print("Lean modules checked",len(files),flush=True)

if __name__ == "__main__":
    tasks = ["restart/check_phases.py","restart/check_interpolation.py","extensions/stress.py","restart/check_endpoints.py"]
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(1) as worker:
        proof = worker.submit(verify,Path(d))
        checks = [(task,execute(root,[sys.executable,task])) for task in tasks]
        proof.result()
        for path, report in checks:
            print(path,report.strip(),sep="\n")
