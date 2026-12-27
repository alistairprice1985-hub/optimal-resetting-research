# Optimal resetting on a Y tree, from stopped expectations to sharp counts

AI utilising a research process developed by Alistair David Bates Price. Unrefereed. Priority unconfirmed.

Read the [statements and proof guide](junction/formal/ORDER.md) first. Run `python3 verify.py` with Python 3.10 or higher and Lean 4.28.0 on PATH for a clean build. The core needs only Lean and Std. See [real/README.md](real/README.md) to include the specializations to the real numbers. Allow several hours for source compilation. Set PROOF_JOBS for parallelism, for example `PROOF_JOBS=2 python3 verify.py`.

This standalone proof snapshot accompanies the [Y-tree preprint](https://github.com/alistairprice1985-hub/optimal-resetting-research/blob/7d5a9a068b31dd4277863d992f2bc2f6873c83c4/junction/junction.pdf). It extends the formal verification described in that version of the paper.

The [clean build](checks.txt) checked all **1,356 core modules and 12 real specializations** in an isolated directory. All 1,557 printed axiom lists were subsets of `propext`, `Classical.choice` and `Quot.sound`. The build log includes some unused-variable warnings. Verify downloaded files with `sha256sum -c SHA256SUMS.txt`.

## Principal results

* [SharpOrder](real/SharpOrder.lean) gives matching bounds on the maximum number of optimal rates and exact prescription on a common interval.
* [SmoothOrderReal](real/SmoothOrderReal.lean) realizes prescribed rates with two polynomial reflecting densities.
* [Junction](real/Junction.lean) treats the first corrections to the uniqueness threshold.
* [ConstantSpeed](real/ConstantSpeed.lean) and [HomogeneousReal](real/HomogeneousReal.lean) separate the case of one speed from two independently chosen reflecting speeds. [MultipleSpeeds](real/MultipleSpeeds.lean) gives two strictly positive optimal rates.
* [StoppedReal](real/StoppedReal.lean) constructs positive stopped expectation functionals with the required evolution and integration identities. Read the [scope note](junction/formal/STOPPED.md) for the distinction between these functionals and a path-space construction.

## Selected axiom reports

```
'Prism.JunctionLink.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Prism.Horizon.short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Prism.Horizon.oneSide' depends on axioms: [propext, Classical.choice, Quot.sound]
'Correct.uniformLower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Correct.Reference.existence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Short.RI.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Band.nearThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.shorter' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.shrinking' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.correction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.regulated' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.sharpBoth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Band.nearThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.sharpOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.sharpAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.prescribe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optical.Taper.order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optical.Taper.perIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optical.Taper.select' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optical.Taper.PolynomialArms.order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optical.Taper.PolynomialArms.perIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Optical.Taper.PolynomialArms.select' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.asPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.polynomialOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.polynomialAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.prescribePolynomials' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.constantLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.constantGlobal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.constantStationary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.constantEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.constantContacts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.twoPositive' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.homogeneousSharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealRestart.stopped' depends on axioms: [propext, Classical.choice, Quot.sound]

```
