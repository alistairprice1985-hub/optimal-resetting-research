"""Run independent checks, failing if a Lean proof depends on sorryAx."""
import subprocess, sys, os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

root = Path(__file__).resolve().parent
def check(path):
    lean = path.endswith(".lean")
    result = subprocess.run([os.getenv("LEAN","lean") if lean else sys.executable, path],
                            cwd=root, capture_output=True, text=True, timeout=180)
    log = result.stdout + result.stderr
    print(path, log, sep="\n")
    if result.returncode or "sorryAx" in log or (lean and "depends on axioms" not in log):
        raise SystemExit(f"Check failed in {path}")
if __name__ == "__main__":
    if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
        raise SystemExit("Python assertions must be enabled")
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(check, ["restart/Restart.lean", "trees/Blocks.lean", "restart/check_phases.py"]))
