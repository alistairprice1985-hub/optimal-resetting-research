# Conditional high-rate proof in Lean 4.28 with Std

All the modules below work over ordered fields. The scale-existence and counting theorems also require the least upper bound property on the unit interval. The main results are `High.boundedList`, `High.disk` and `High.cauchyBound`. The first extends the conditional count from CountUpper. The latter two prove estimates used in its analytic hypotheses. They do not discharge those hypotheses in full.

## Cutoff and count

* High and HighAnchor use the second jets and mean formula in YLow. A nonempty segment has the log slope of its Dirichlet solution S and three energy ratios C/S, D/S and E/C. Given differentiability with a quadratic remainder, `energyTouch` proves the first jet identity from a supporting affine majorant touching at the current rate. For E/C the free endpoint is on the left. An absent segment has the identity transfer matrix. Multiplying the two blocks bounds all four path slopes. `anchor` proves positivity of M, the derivative anchor M ≤ 2rM′, and M′ > 0 whenever twice the sum of the two S slopes is at least three.
* HighSpectrum and HighScale prove existence and uniqueness of the crossing r in [1/K,384] and exclude stationary points at and above r. These results use the original clock. The spectrum consists of positive reciprocal eigenvalues for the two Dirichlet path pieces together. Its log slope is given by the supremum of the partial sums of rv/(1+rv). The proof uses strict monotonicity and the nonincreasing slope divided by r, without assuming continuity of the series.
* HighInput derives the spectrum input from normalized Taylor products, the first Taylor coefficient at most K, and three reciprocal eigenvalues at least 1/384. For the manuscript the first coefficient bound follows by the Volterra estimate K(b²+c²)/6. The three eigenvalues can come from the longer segment by testing with its first three sine modes, since its length is at least 1/2, the density at least one and 36π² < 384. These spectral and Volterra identifications are external arguments.
* HighCount constructs the scaled center Z² = Kr and restricts any given finite ordered stationary list with multiplicities to the crossing. The initial list may have any upper endpoint b. With the normalized derivative ladder, transfer identity, spectrum and `Count.Analytic` at the crossing, `boundedList` gives n⁴ ≤ 10¹⁵ A¹² K D². See count-notes.md for the analytic alternatives and constants.

## Growth at the crossing

Use scaled rates for these estimates when imposing reciprocal eigenvalues ≤ 1. Thus r is now K times the original crossing, and the density is divided by K. For original units the fixed-factor estimate `High.fixed` does not need the reciprocal upper bound.

* HighProduct and HighPoly prove finite product bounds by Bernoulli inequalities, using the total log slope budget four. At most eight factors can have rv > 1. HighCoef treats all normalized derivatives of the product and its first divided difference (product minus one)/t by coefficient recurrences. HighGrowth passes to suprema of the nonnegative finite Taylor coefficients. HighLog derives the log derivative sum and budget from these expansions and the jet slope bound.
* HighPath applies those estimates to P, S, V and W at the crossing. For every Taylor order j and t ≥ 0, the coefficient at t is at most 2⁶⁴ times that at r for t ≤ 9r. It is at most 2⁶⁴(1+t)⁸ times that at any nonnegative s for t ≤ 4r. The constants are loose. In `Representation`, P uses C as its parent product, while S, V and W use their own products. A zero path coefficient is allowed.

## Admittance and pole estimates

* HighArm derives the quadratic positivity condition `YLow.Spectral` from the first three Stieltjes moments, passing signed linear combinations to the limit by a simultaneous approximation. The nonnegative weights are the individual contributions at the reference rate r. Zero weights are allowed.
* HighPole and HighClear use d = τ² in the same units as r. A mode with pole distance μ has numerator modulus u = |μ+z| and normalized clearing factor u/(μ+d). For each of the first n modes the corresponding factor is removed before evaluating the cleared summand, even if u = 0. Remaining modes satisfy μ > 100d. Given the radial triangle bounds for |z| ≤ 90d, `clearedBounds` gives |Q| ≤ 90ⁿ and d times the sum of the cleared moduli at most 20r 90ⁿ ρ(r). The partial sum bounds hold independently of existence of a sum. At the anchor, u ≥ μ and 4u ≥ d imply 5ⁿ |Q| ≥ 1.
* HighBudget and HighDisk combine both arms with path growth. Given the triangle inequality for the cleared transfer expression J, `disk` gives d|J| ≤ 36000 · 2⁶⁴ r 90ⁿ 90ᵏ M(r) for 16d ≤ r and |z| ≤ 90d, together with the derivative anchor. Only one power of r/d is lost for the mixed term.
* HighHalf proves the half-plane modulus comparison by squaring in real coordinates, then X² times the spectral majorant at z² is at most 9r ρ(r) for X = Re z > 0 and |z|² ≤ 9r. HighH derives X⁴ |M(z²)| ≤ 2916000 · 2⁶⁴ r² M(r) from these arm bounds and the transfer triangle inequality. Given the Cauchy estimate on a circle of radius X/4 and this growth bound at a maximizing point, `cauchyBound` yields X⁶ |H(z)| ≤ 93312000 · 2⁶⁴ r³ for H(z) = r M′(z²)/M(r).

## Scope and build

The ODE and stochastic identifications, energy minimization, existence and convergence of the spectral expansions, their complex extensions, the actual Cauchy and Jensen theorems, and the remaining analytic inputs in CountUpper are outside these files. In particular the real inequalities for moduli use specified scalar identities or inequalities, and the derivative estimate takes the Cauchy inequality as an input. These are conditional theorems, not a verification of the full manuscript.

After building CountUpper and its dependencies, run from this directory.

~~~sh
export LEAN_PATH=.:../../restart
for m in High HighAnchor HighSpectrum HighScale HighCount HighProduct HighPoly HighCoef HighGrowth HighLog HighInput HighPath HighArm HighPole HighClear HighBudget HighDisk HighHalf HighH
do
  lean -j 2 -o "$m.olean" "$m.lean" || exit 1
done
~~~
