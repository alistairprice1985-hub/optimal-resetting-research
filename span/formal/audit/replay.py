"""Replay each compiled Brownian proof against its declared imports in Lean 4.28."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


SOURCES = Path(__file__).resolve().parents[1] / "lean"


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def configuration(work):
    lean = shutil.which(os.getenv("LEAN", "lean"))
    check(lean, "Set LEAN to the Lean 4.28.0 compiler.")
    lean = Path(lean).resolve()
    checker = lean.with_name("leanchecker")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    check("version 4.28.0," in version and checker.is_file(), "Expected Lean 4.28.0 and leanchecker.")
    mathlib = Path(os.environ["MATHLIB_DIR"]).resolve()
    extra = os.getenv("EXTRA_MATHLIB_PATH", "").split(os.pathsep)
    paths = [work] + [Path(p).resolve() for p in extra if p]
    paths.append(mathlib / ".lake/build/lib/lean")
    paths.extend(sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean")))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
               PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    return checker, env, version


def replay(work, checker, env, source):
    name = source.stem
    check(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), f"Unexpected name {name}")
    obj = work / (name + ".olean")
    record = json.loads((work / (name + ".json")).read_text(encoding="utf-8"))
    src_sha, obj_sha = digest(source), digest(obj)
    check(src_sha == digest(work / source.name) == record["inputs"]["source"],
          f"Source mismatch for {name}")
    check(obj_sha == record["object"], f"Object mismatch for {name}")
    for dep, value in record["inputs"]["dependencies"].items():
        check(digest(work / (dep + ".olean")) == value, f"Dependency mismatch for {name}")
    run = subprocess.run([checker, "--verbose", name], cwd=work, env=env,
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(run.returncode == 0 and run.stdout.strip() == "replaying " + name,
          f"Replay failed for {name}\n{run.stdout}")
    check(digest(obj) == obj_sha, f"Object changed during replay for {name}")
    return f"PASS {name} {src_sha} {obj_sha}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="A completed build from verify.py --work WORK")
    parser.add_argument("--jobs", type=int, default=1, help="Concurrent checker processes")
    args = parser.parse_args()
    work = args.work.resolve()
    sources = sorted(SOURCES.glob("*.lean"))
    check(sources and [p.stem for p in sources] == (work / "ProofModules.txt").read_text().splitlines(),
          "Build and proof source lists differ")
    checker, env, version = configuration(work)
    print(version, flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for line in pool.map(lambda p: replay(work, checker, env, p), sources):
            print(line, flush=True)
    print(f"Replayed {len(sources)} project modules against their imports")


if __name__ == "__main__":
    main()
