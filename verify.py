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

def kernel_replay(tmp, paths):
    """Run Lean's own replay in a fresh environment. This can take hours."""
    checker = Path(lean).resolve().with_name("leanchecker")
    if not checker.is_file():
        raise RuntimeError("LEAN_REPLAY=1 requires leanchecker next to lean")
    env = {**os.environ,"PATH":str(checker.parent)+os.pathsep+os.environ["PATH"],
           "LEAN_PATH":os.pathsep.join(map(str,paths))}
    lines = [s for s in (tmp/"Inventory.lean").read_text().splitlines()
             if s.startswith("import ") and s != "import Lean"]
    (tmp/"ReviewWhole.lean").write_text("".join(s+"\n" for s in lines))
    execute(tmp,[lean,"-j","1","-o","ReviewWhole.olean","ReviewWhole.lean"],env)
    print("Replaying the aggregate and its imports in a fresh Lean environment.",flush=True)
    subprocess.run([checker,"--fresh","--verbose","ReviewWhole"],check=True,cwd=tmp,env=env)
    print("Fresh Lean replay passed.",flush=True)

def audit(tmp, paths, srcs):
    """Review every declaration in the selected project modules in one environment."""
    names = {src.stem for src in srcs}
    if len(names) != len(srcs):
        raise ValueError("Duplicate project module")
    imported = set()
    for src in srcs:
        if (tmp/src.name).read_bytes() != src.read_bytes() or not (tmp/(src.stem+".olean")).is_file():
            raise ValueError("Missing object or source mismatch for "+src.name)
        imported.update(re.findall(r"^import (\w+)",src.read_text(),re.M))
    missing = imported - names - {"Std","Mathlib"}
    if missing:
        raise ValueError(f"Missing imports {sorted(missing)}")
    imports = "".join("import "+n+"\n" for n in sorted(names - imported))
    body = (root/"audit/CheckAxioms.lean.in").read_text()
    (tmp/"Inventory.lean").write_text(imports+body)
    (tmp/"ProofModules.txt").write_text("".join(n+"\n" for n in sorted(names)))
    output = execute(tmp,[lean,"-j","1","Inventory.lean"],
                     {**os.environ,"LEAN_PATH":os.pathsep.join(map(str,paths))})
    if "Loaded "+str(len(names))+" project modules" not in output or "All constants axiom union" not in output:
        raise ValueError(output)
    print(output.strip(),flush=True)
    if os.getenv("LEAN_REPLAY") == "1":
        kernel_replay(tmp,paths)

def verify(tmp):
    files = list(root.glob("restart/*.lean")) + list(root.glob("trees/*.lean")) + list(root.glob("junction/formal/*.lean")) + list(root.glob("switches/formal/*.lean"))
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
        specialized = []
        for name in ("Realize", "Applications", "SwitchReal", "Junction", "Certified", "SharpOrder", "RealPolynomial", "SmoothOrderReal", "ConstantSpeed", "MultipleSpeeds", "StoppedReal", "SemigroupReal", "HomogeneousReal", "RelativeReal", "SmallBarrierReal", "ContrastReal",
                     "SemigroupSpace", "SemigroupSample", "SemigroupRead", "SemigroupRiesz", "SemigroupAction", "SemigroupMeasure", "SemigroupOpenMass", "SemigroupKernels", "SemigroupTreeKernel", "SemigroupKernelReal", "SemigroupRecords", "SemigroupGrid", "SemigroupPathSpace", "SemigroupPair", "SemigroupClock", "SemigroupTailLaw", "SemigroupPartialMean", "SemigroupExpectation", "SemigroupStoppedPath", "SemigroupCylinder", "SemigroupCondition", "SemigroupEvents", "SemigroupPaths", "SemigroupProcessReal", "PhysicalLog", "PhysicalPhi", "PhysicalDerivative", "PhysicalTable", "PhysicalCount", "PhysicalDepth", "PhysicalMaximum", "PhysicalOrder", "SearchProcesses", "PhysicalCut", "PhysicalMatched", "PhysicalAttachments", "PhysicalSmooth",
                     "FineResource", "FineTail", "FineGeometry", "FineLengths", "FineAttain", "FineBinomial", "FineSpread", "FineSides", "FineBudget", "FineCentres", "FineOrder", "FineSize", "FineMetric", "FineClip", "FineDyadic", "FineExact", "FinePrice", "FineLower", "FineCeiling", "FineMaximum",
                     "SoftBarrierReal", "SoftBarrierMax", "FineLargeScale", "FineLargeBound", "FineLargeOrder", "FineUnified",
                     "FixedLog", "FixedProduct", "FixedUpper", "FixedReduction", "FixedTally", "FixedEffective", "FixedRange", "FixedOffer", "FixedFar", "FixedBudget", "FixedPsi", "FixedChoice", "FixedMultiplicity", "FixedCopies", "FixedPosition", "FixedPositionLaw",
                     "FixedLocalStrict", "FixedLocalOffer", "FixedLocalRival", "FixedLocalWells", "FixedLocalScale", "FixedLocalSplit", "FixedLocalLong", "FixedLocalPrice", "FixedLocalLists", "FixedLocalAttain", "FixedLocalOrder", "FixedLocalOnly", "FixedLocalUnique", "FixedLocalBoth",
                     "FixedFront", "PositionCapShapes", "FixedFrontLimit", "FixedFrontOffer",
                     "PositionCapSides", "FixedFrontLaw", "PositionCapScale", "PositionRoom",
                     "PositionCapReal", "PositionBandChoice", "PositionCapWeight", "PositionQuanta",
                     "PositionCapProvision", "PositionCapFrame", "PositionFineReal", "PositionRoomPlan",
                     "PositionWitness", "PositionAchieve", "PositionMiddle", "PositionShift",
                     "PositionClasses", "PositionBargain", "PositionResolution",
                     "SemigroupDarDerivative", "SemigroupSmooth", "SemigroupUpcross", "SemigroupFlatTest",
                     "SemigroupOneSided", "SemigroupTrading", "SemigroupPlane", "SemigroupStrategy",
                     "SemigroupPlaneBump", "SemigroupCrossBound", "SemigroupDownward", "SemigroupOscillation",
                     "SemigroupSeparation", "SemigroupCadlag", "SemigroupExcessive", "SemigroupPathMoments",
                     "SemigroupRegularPaths", "SemigroupTranslated", "SemigroupVersion", "SemigroupStable",
                     "SemigroupTreeExcessive", "SemigroupVersionLaw", "SemigroupShiftRates", "SemigroupTreeCriterion",
                     "SemigroupRegularize", "SemigroupTwoRates", "SemigroupCadlagReal", "SemigroupRare",
                     "SemigroupStoppingGrid", "SemigroupRestartPair", "SemigroupDissipation", "SemigroupTreeStable",
                     "SemigroupJumpGrid", "SemigroupAfterStop", "SemigroupFirstReset", "SemigroupWeakAct",
                     "SemigroupRemoveReset", "SemigroupNoCross", "SemigroupStopHistory", "SemigroupStopTests",
                     "SemigroupApproximateReset", "SemigroupJumpLaw", "SemigroupStrongMarkov", "SemigroupRenewal",
                     "SemigroupRareTree", "SemigroupStopping", "SemigroupTreeRenewal", "SemigroupDiffusion",
                     "SemigroupRatePair", "SemigroupAtClock", "SemigroupDiffusionReal", "SemigroupHistoryPayoff",
                     "SemigroupClockIntegral", "SemigroupAliveTest", "SemigroupSplice", "SemigroupTransport",
                     "SemigroupLateWindow", "SemigroupSpliceHistory", "SemigroupLimitHistory", "SemigroupAttempts",
                     "SemigroupFixedRing", "SemigroupTrialSuccess", "SemigroupTapePath", "SemigroupSpliceTests",
                     "SemigroupClockCost", "SemigroupHeadTail", "SemigroupTapeVisits", "SemigroupCompletion",
                     "SemigroupRegeneration", "SemigroupCapped", "SemigroupExponentialReward", "SemigroupIndependent",
                     "SemigroupHitLaplace", "SemigroupRegenerationReal", "SemigroupRepeated", "SemigroupSpliceReward",
                     "SemigroupRestartTransform", "SemigroupReplayLaw", "SemigroupTailTransfer", "SemigroupReplayStep",
                     "SemigroupMomentRadius", "SemigroupRateCoupling", "SemigroupResetCount", "SemigroupSignature",
                     "SemigroupThreshold", "SemigroupFullReplay", "SemigroupSecondDifference", "SemigroupTapeFormula",
                     "SemigroupAllSitesReplay", "SemigroupResetDelays", "SemigroupDifferenceLimit", "SemigroupSharedClock",
                     "SemigroupVariance", "SemigroupProtocol", "SemigroupRateSpace", "SemigroupSignatureReal",
                     "SemigroupJointRates", "SemigroupVariationReal", "SemigroupCommonPath", "SemigroupExperimentReal",
                     "SemigroupCommonReal",
                     "LaunchRates", "LaunchReported", "RealContactTaylor", "LaunchComparisons",
                     "RealContactProduct", "LaunchLaw", "RealContactSign", "LaunchExact",
                     "LaunchLocalDesign", "LaunchDesign", "LaunchLocal", "LaunchLocalContrast",
                     "LaunchMultiplicity", "LaunchLocalCurve",
                     "RealContactFixed", "LaunchFixedMultiplicity",
                     "TailJoint", "TailWinners", "TailPeak", "LaunchBeneficial",
                     "LaunchHeight", "RealContactBudget", "LaunchBudget",
                     "LaunchWindows", "LaunchRangeDesign", "LaunchComponents"):
            path = root/"real"/(name+".lean")
            specialized.append(path)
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

        audit(tmp,paths,files+specialized)
    else:
        print("Core check only. Set MATHLIB_DIR for the real and probability theorems.",flush=True)
        audit(tmp,[tmp],files)

if __name__ == "__main__":
    tasks = ["restart/check_phases.py","restart/check_interpolation.py","extensions/stress.py","restart/check_endpoints.py", "restart/check_four_state.py",
             "interval/examples.py", "junction/constant.py", "junction/physical.py", "junction/resolution.py", "junction/windows.py", "junction/local_certificate.py",
             "junction/homogeneous_check.py", "junction/phase_check.py", "junction/residue.py", "junction/threshold_certificate.py", "junction/first_check.py", "extensions/design.py", "switches/test.py", "switches/three.py", "switches/uniform.py", "switches/joint.py", "switches/spacing.py", "switches/dimension.py"]
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(1) as worker:
        proof = worker.submit(verify,Path(d))
        checks = [(task,execute(root,[sys.executable,task])) for task in tasks]
        proof.result()
        for path, report in checks:
            print(path,report.strip(),sep="\n")
