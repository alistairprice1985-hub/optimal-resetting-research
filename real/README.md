# Specializing the checked results to the real line

The core proofs use ordered field operations from Lean's standard library, together with the least-upper-bound property for sets in the unit interval containing zero. The latter is an explicit hypothesis. In `Realize.lean`, `RealRestart.complete` discharges it using Mathlib's least-upper-bound theorem for the real numbers.

## Reproduce

We used Lean 4.28.0 and the Mathlib v4.28.0 checkout at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. With that toolchain available, run the following in a checkout of this research repository. Install the Python requirements as described at the root before verification.

```sh
git clone --branch v4.28.0 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib28
(cd ../mathlib28 && lake build Mathlib.Data.Real.Archimedean)
MATHLIB_DIR="$(cd ../mathlib28 && pwd)" python3 verify.py
```

To use another existing checkout at the same commit, set `MATHLIB_DIR` to that directory. The checker uses the standard library for every core module and allows the Mathlib path for the specializations. The build can take several hours on a small machine. `PROOF_JOBS` controls the number of concurrent compiler processes.

## Reading the statements

* `Realize.lean` contains real instances of the finite-state exponent bounds, matching examples and restart results.
* `Applications.lean` covers the junction cutoff and its sharpness in both orientations. The piecewise-continuous case uses one-sided limits. `regulated` gives the bound at fixed junction position. It supplies a spatial solution and identifies expectations under any stopped law satisfying the stated occupation and propagation equations.
* `SwitchReal.lean`, when included in the checked snapshot, specializes the finite-state switch-count and cost-prescription results.

The files also print the axioms used by their principal theorems. Using actual real numbers does not construct a stochastic process from an underlying sample space. See the formal scope notes for what is assumed about the process.

