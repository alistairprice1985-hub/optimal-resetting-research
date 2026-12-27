# Specializing the checked results to the real line

The core proofs use ordered field operations from Lean's standard library, together with the least-upper-bound property for sets in the unit interval containing zero. The latter is an explicit hypothesis. In `Realize.lean`, `RealRestart.complete` discharges it using Mathlib's least-upper-bound theorem for the real numbers.

## Reproduce

We used Lean 4.28.0 and the Mathlib v4.28.0 checkout at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. With that toolchain available, run the following in a checkout of this research repository. The proof-only supplement requires Python 3.10 or higher, using only the standard library.

```sh
git clone --branch v4.28.0 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib28
(cd ../mathlib28 && lake build Mathlib.Data.Real.Archimedean Mathlib.Algebra.Polynomial.Eval.Defs)
MATHLIB_DIR="$(cd ../mathlib28 && pwd)" python3 verify.py
```

To use another existing checkout at the same commit, set `MATHLIB_DIR` to that directory. The checker uses the standard library for every core module and allows the Mathlib path for the specializations. The build can take several hours on a small machine. `PROOF_JOBS` controls the number of concurrent compiler processes.

## Reading the statements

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

The files also print the axioms used by their principal theorems. Using actual real numbers does not construct a stochastic process from an underlying sample space. See the formal scope notes for what is assumed about the process.

