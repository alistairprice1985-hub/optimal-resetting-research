# How to read the sharp-order proof

AI utilising a research process developed by Alistair David Bates Price. Unrefereed, 27 December 2026 UTC. Priority remains under review.

## Joint upper and lower bounds

The entry point for the real line is [RealRestart.sharpOrder](../../real/SharpOrder.lean). In [TaperOrder](TaperOrder.lean) the proof works in any linearly ordered field with completeness on the unit interval. The parameters are the upper speed-density bound K ≥ 1 and two prescribed positive reflecting lengths L₁ and L₂. The lower bound on the speed density is one. The distance from the start to the target is one. Between them, the junction is at distance b from the start and c from the target. The two density functions on the reflecting segments can be different.

Write L = min(L₁,L₂). An [Index](TaperIndex.lean) consists of u = min(1,L) and a nonnegative integer k. For L ≤ 1 we can use k = 0. For L ≥ 1 take 2ᵏ ≤ min(K,L) ≤ 2ᵏ⁺¹. The theorem proves the existence of an index and the conclusions hold for every index. The two bounds use the **same** quantity

    A = 1 + K u² (1 + k)².

* [Ceil](TaperCeil.lean) proves m⁴ ≤ 10⁸¹ A for every list of m distinct local minima, including zero if applicable. It also bounds the fourth power of the number of positive stationary rates counted with multiplicity by the same quantity. This applies to every admissible junction position and every triple of regulated densities within the bounds.
* [Attain](TaperAttain.lean) supplies a single pair of admissible reflecting profiles and m distinct global minimizers with A ≤ 10¹⁶¹ m⁴. It uses unit density on the start-to-target path and b = u/2. [Harvest](Harvest.lean) selects the number of minima from the budget. The construction for a single minimum can use constant density.

Consequently the maximum number of distinct global minima, and separately the maximum number of distinct local minima, has order

    1 + K^(1/4) sqrt(log(1 + min(K,L))).

For L ≤ 1, log(1+L) lies between L/2 and L. For L ≥ 1, the logarithm is comparable to 1 + k by the dyadic inequalities. The logarithmic expression is an interpretation of the formal inequalities. The constants are too large for practical prediction of a transition.

The mean is the same [canonical function](JunctionLinkZero.lean) as in the [upper proof](HORIZON.md). It is uniquely characterized by the spatial equations for the generator f″/w on each edge, Kirchhoff matching without holding, and the reset term. Its identification with the expected hitting time is quantified over all stopped laws satisfying the stated generator identities. No underlying probability space is constructed.

## Exact prescription

[RealRestart.prescribe](../../real/SharpOrder.lean) is stronger than a count. For m ≥ 1 put n = 2m. Choose b in (0,1/2], H ≥ 1, with H³ ≤ n and exp(H/4) ≤ min(n,L₁/b,L₂/b). If

    K b² H² ≥ 10⁷⁶ n⁴,

there is one positive interval of width at least 2/(10⁴⁴ n³) and one level B/b, with B H² = 64 · 10⁶⁸ n⁴, such that *every* m-element list of rates in this interval can be realized. The medium may depend on the list. Its global minimizers are exactly the members of that list. Repeated entries are allowed. The theorem specifies the whole minimizing set even if some entries coincide.

## Proof map

1. [Growth](Growth.lean) fixes all small parameters in advance. [Place](Place.lean) uses a monotone change of variables to place the nodes in the interpolation interval. Each prescribed rate gives two adjacent identical interpolation nodes.
2. [TaperField](TaperField.lean) obtains the path factors from the unit-density Volterra series. [TaperIdeal](TaperIdeal.lean) rewrites the defect in a coordinate in which Newton interpolation can preserve a global sign. [TaperSlope](TaperSlope.lean) bounds first differences of the coefficients of the resulting polynomial.
3. [OpticJoinFinal](OpticJoinFinal.lean) gives continuous families of finite reflecting profiles via discrete scattering and an optical grid. [Lens](Lens.lean) bounds their analytic error. [TaperGuards](TaperGuards.lean) controls the response on the real axis.
4. [FixBlueprint](FixBlueprint.lean) turns the analytic estimate into a divided-difference bound. [TaperCancellation](TaperCancellation.lean) uses a proved finite-dimensional fixed point theorem to remove errors at the nodes while retaining a strict inequality elsewhere.
5. [TaperMiddle](TaperMiddle.lean) proves the exact contacts throughout the interpolation region. [TaperTotal](TaperTotal.lean) excludes additional optima at every other nonnegative rate. [TaperSetup](TaperSetup.lean) verifies the physical change of units. [TaperSelect](TaperSelect.lean) identifies the resulting minimizers with the given list.

## Polynomial reflecting profiles

[RealRestart.polynomialOrder](../../real/SmoothOrderReal.lean) strengthens the lower bound above. For prescribed lengths and contrast the two speed densities are evaluations of polynomials over the real numbers. The construction is smooth on each reflecting segment up to its two endpoints. Unit path density need not agree with the reflecting densities at the attachment sites. There is no uniform upper bound on the degree or on derivatives. The statement [RealRestart.prescribePolynomials](../../real/SmoothOrderReal.lean) preserves the interval, level and exact minimizing set for **every** prescribed list.

The proof smooths the entire parameter family before solving the interpolation conditions. [ProfileMain](ProfileMain.lean) proves continuity of the primitives despite the moving tile boundaries. [BernMain](BernMain.lean) interpolates cell averages by a Bernstein polynomial, preserving segment mass exactly and staying in the original density range. The Wronskian estimate in [SmoothLimit](SmoothLimit.lean) controls admittance error by the maximum difference of primitives. A common approximation degree works across the parameter family. [SmoothDisk](SmoothDisk.lean) recovers the complex estimate and [SmoothGuards](SmoothGuards.lean) recovers the one-sided real bounds. [SmoothInstall](SmoothInstall.lean) then reapplies the fixed point argument, including the physical rescaling. The exact list and growth theorems follow in [SmoothSelect](SmoothSelect.lean) and [SmoothOrder](SmoothOrder.lean).

## Unit density throughout

[RealRestart.constantLocal](../../real/ConstantSpeed.lean) proves the uniqueness of a positive local minimum, conditional on existence. [RealRestart.constantEndpoint](../../real/ConstantSpeed.lean) bounds the stationary multiplicity including zero. Read the [interface notes](clear-notes.md) and [series argument](Variation.md) for the definitions. The result allows coexistence between zero and a positive optimum. It does not cover different constant densities on the path and the two reflecting arms.

## Realized expectations and unequal arm densities

[RealRestart.stopped](../../real/StoppedReal.lean) constructs positive linear stopped expectation functionals for every admissible medium and every nonnegative reset rate. Their mean absorption time equals the rate curve used throughout the bounds. See the [construction](STOPPED.md) for the exact weak formulation. The proof does not construct sample paths.

[RealRestart.homogeneous](../../real/HomogeneousReal.lean) bounds the stationary count with multiplicities by three, including zero, and the number of local minima by two for arbitrary regulated path density and separately constant reflecting densities. Both bounds reduce to one if either reflecting arm is absent. [RealRestart.homogeneousSharp](../../real/HomogeneousReal.lean) attains both bounds with three simple positive stationary points and exactly two global optima. The [discrete proof](arm-absolute.md) uses a recurrence for Taylor coefficients. [RealRestart.twoPositive](../../real/MultipleSpeeds.lean) gives the parameters of the example.

The relative-barrier theorems are separate claims. Kernel checking cannot determine originality or physical applicability.

