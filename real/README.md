# Specializing the checked results to the real line

The core proofs use ordered field operations from Lean's standard library, together with the least-upper-bound property for sets in the unit interval containing zero. The latter is an explicit hypothesis. In `Realize.lean`, `RealRestart.complete` discharges it using Mathlib's least-upper-bound theorem for the real numbers.

## Reproduce

We used Lean 4.28.0 and the Mathlib v4.28.0 checkout at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. With that toolchain available, run the following in a checkout of this research repository. Install the Python requirements as described at the root before verification.

```sh
git clone --branch v4.28.0 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib28
test "$(git -C ../mathlib28 rev-parse HEAD)" = 8f9d9cff6bd728b17a24e163c9402775d9e6a365
modules="$(cat real/mathlib-modules.txt)"
(cd ../mathlib28 && lake build $modules)
MATHLIB_DIR="$(cd ../mathlib28 && pwd)" python3 verify.py
```

To use another existing checkout at the same commit, set `MATHLIB_DIR` to that directory. The checker uses the standard library for every core module and allows the Mathlib path for the specializations. The build can take several hours on a small machine. `PROOF_JOBS` controls the number of concurrent compiler processes.

The [module list](mathlib-modules.txt) includes all direct Mathlib imports, including probability and measure theory. The verifier builds the project sources in a fresh temporary directory, checks the printed axiom reports and runs a declaration audit. The audit collects axiom dependencies of every theorem and every constant from the imported project modules, using the same traversal as Lean's axiom collector. The allowed set consists of propositional extensionality, classical choice and quotient soundness. For an additional replay in a fresh Lean environment, set `LEAN_REPLAY=1` for the verification command. This uses Lean's own kernel and can add several hours.

## Start with the first-visit results

[LaunchLaw.lean](LaunchLaw.lean) collects the principal count theorems. [LaunchReported.lean](LaunchReported.lean) defines the random experiment and identifies its expected first-visit time. [LaunchBeneficial.lean](LaunchBeneficial.lean) and [LaunchHeight.lean](LaunchHeight.lean) control stationary rates after an improvement or a sufficiently low value. See [the formal guide](../junction/FORMAL.md) for exact meanings, limitations, contact orders and the count of separately resolved minima.

## Additional statements

* `Realize.lean` contains real instances of the finite-state exponent bounds, matching examples and restart results.
* `Applications.lean` covers the junction cutoff and its sharpness in both orientations. The piecewise-continuous case uses one-sided limits. `regulated` gives the bound at fixed junction position. It supplies a spatial solution and identifies expectations under any stopped law satisfying the stated occupation and propagation equations.
* `SwitchReal.lean`, when included in the checked snapshot, specializes the finite-state switch-count and cost-prescription results.
* `Junction.lean` gives a fourth-power bound for the stationary count using only one reflecting length, a bound for shrinking lengths, and the two sharp first corrections to the uniqueness threshold.
* `Certified.lean` links both count bounds to the same mean, quantified over all finite lists of distinct local or global minima. See the [proof guide](../junction/formal/HORIZON.md).

* [SharpOrder.lean](SharpOrder.lean) puts the matching upper and lower bounds in the same statement and gives the interval theorem for exact prescriptions. The [guide](../junction/formal/ORDER.md) explains the quantifiers.
* [SmoothOrderReal.lean](SmoothOrderReal.lean) proves the same results with both reflecting densities given by actual Mathlib real polynomials, via [RealPolynomial.lean](RealPolynomial.lean).
* [ConstantSpeed.lean](ConstantSpeed.lean) gives the bound on stationary multiplicity and uniqueness of a strictly positive local minimum when all densities equal one.

* [StoppedReal.lean](StoppedReal.lean) proves existence of positive weak stopped laws throughout the rate family and identifies their means. See the [construction](../junction/formal/STOPPED.md).
* [HomogeneousReal.lean](HomogeneousReal.lean) gives exact stationary and local-minimum bounds for separately constant reflecting segments and a sharp example. [MultipleSpeeds.lean](MultipleSpeeds.lean) spells out the numerical parameters.

The files also print the axioms used by their principal theorems. The older stopped-law results are conditional comparisons. The later experiment and path proofs add a probability space, independent exponential clocks and first-visit times.

