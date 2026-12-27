# Finite Laguerre bounds and contact orders

The 58 Lean files in `GapOrder.txt` form one group over Mathlib. All definitions and results are in `BrownianSpan`. Importing `GapMinima` brings in the full group. The real parameter is the square root of the reset rate in diffusion units.

## Checking the proofs

Use Lean 4.28.0 and Mathlib at commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365` (v4.28.0). Obtain the Mathlib cache including `Mathlib.Analysis.Real.Pi.Bounds`. If that module is absent, run `lake build Mathlib.Analysis.Real.Pi.Bounds` in Mathlib. With `MATHLIB` set to the absolute checkout path, run this from the directory containing the sources.

```sh
set -eu
out=$(mktemp -d)
cp Gap*.lean GapOrder.txt "$out/"
cd "$MATHLIB"
base=$(lake env printenv LEAN_PATH)
lean=$(lake env sh -c 'command -v lean')
cd "$out"
export LEAN_PATH="$out:$base"
"$lean" --version
while IFS= read -r stem; do
    "$lean" -j 1 -o "$stem.olean" "$stem.lean" >"$stem.log" 2>&1 || {
        cat "$stem.log"
        exit 1
    }
done < GapOrder.txt
grep -h 'depends on axioms' Gap*.log
printf 'Build output in %s\n' "$out"
```

The initial verification compiled each file after its dependencies. The final dependency and timestamp audit found 58 compiled modules and 87 axiom reports. Only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` occur. Nine style warnings concern unused simp arguments or tactic sequencing. No external certificates or numerical interval scripts enter these results.

## Reading the theorems

* `Layout n` is a probability law on exactly n distinct positive real sites. Its transform is F(q) = ∑ pᵢ exp(−qxᵢ), and `Layout.time` is (1−F)/(q²F) on q>0. The stochastic interpretation of that formula is an input to the manuscript.
* `finiteLaguerre` in `GapExtreme` constructs the four extreme roots for every m≥2. The polynomials `lag m` and `lagOne m` are m! times the ordinary and parameter-one Laguerre polynomials, respectively, specified by their recurrence. The proof includes first and last root estimates, v−b>1 and the strict ratio comparison. The explicit `floorNode` is ℓ(1−33ℓ/(50mπ)).
* `flatUpper` and `flatExistence` in `GapTheorem` give an actual m-site law for every m≥2. Its time has a unique positive global minimizer at q=1. Derivatives of orders 1 through 2m−1 vanish there and the derivative of order 2m is strictly positive. Every pairwise site ratio is at most b/`floorNode`, strictly below v/ℓ.
* `Layout.lowerAt` in `GapScale` applies to **any** finite n-site law. If those first 2m−1 derivatives vanish at a positive s, some scaled site exceeds any prescribed zero of the ordinary degree-m Laguerre polynomial and another lies strictly below any prescribed zero of the parameter-one polynomial. In particular the span exceeds their extreme ratio. The argument uses integration by parts on min(t,xᵢ) exp(−t) and strict integral comparisons with ordinary Laguerre trial polynomials.
* `Layout.contactCount` in `GapAtRate` bounds the sum of arbitrary prescribed multiplicities at a common positive level by 2n. The statement accepts a finite set of positive locations with a separate order at each. `Layout.saturation` in `GapSaturation` proves that at equality with positive even orders, they are exact and the objective is strictly higher everywhere else. `Layout.minimizerCount` and `Layout.doubleSaturation` in `GapMinima` give the corresponding claims for distinct optimum locations.

## Differences of method

The proofs use the actual signed sine moment integrals, strict positivity on polynomial squares, and the two Rayleigh bounds. The construction in `GapBase` through `GapQuadrature` obtains the next monic orthogonal polynomial by a partial-fraction recursion and proves interlacing. The resulting weights are positive and exact through degree 2m−1. The mass estimate in `GapFlow` through `GapMass` uses the same shifted Taylor minorant as the manuscript, bounding the error through a forced second-order differential equation. `GapConnect` obtains normalization by the closed graph of bounded rule arrays and uniqueness of the mass, without assuming continuity of any ordering of the nodes.

For the zero count the compactly supported integral
```
δ(q) = ν² ∑ pᵢ ∫₀^{xᵢ} exp(−qt) dt − q F(q)
     = qν² F(q) [time(q) − 1/ν²]     (q > 0)
```
is especially useful. Applying each operator D+xᵢ twice kills every point term. What remains is an integral of a nonzero square, strictly positive. Rolle interlacing in `GapInterlace` and `GapPeel` counts the losses, and `GapParity` proves the necessary local sign property by two mean value steps at a time.

## Limits

The flat upper construction gives a single high-order optimum. The extension to m distinct optima requires the manuscript's splitting argument. The general lower bound for distinct contact centers requires compression of the exponential system. This Lean group does not formalize those steps, weak convergence for compact laws, perturbations to smooth densities, or the numerical classification of competing minimizers. None of these claims follows solely from the flat-contact result.
