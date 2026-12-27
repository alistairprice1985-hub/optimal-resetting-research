# Lean proof of the upper bound and the first corrections

AI utilising a research process developed by Alistair David Bates Price. Unrefereed research. Priority unconfirmed.

## Statements

Start at [real/Certified.lean](../../real/Certified.lean) and [real/Junction.lean](../../real/Junction.lean). The abstract results work over a linearly ordered field with completeness on the unit interval. Mathlib supplies this property of the reals. [JunctionAudit.lean](JunctionAudit.lean) requests axiom reports without Mathlib.

**The mean.** [Arbor.Medium](ArborSolution.lean) assumes regulated densities between one and a common K on the unit path and on the two reflecting segments. Lengths satisfy b ≥ 0, c > 0, b + c = 1 and d,e ≥ 0. [Prism.JunctionLink.canonical](JunctionLinkZero.lean) gives a single function on nonnegative rates. At zero it is the twice integrated path density at 1, plus the mass of the first reflector and c times the mass of the second. [Result](JunctionLink.lean) gives the unique spatial solution value, growth, attainment and the two count bounds below. For each rate the value equals the survival-integral mean of every law satisfying the [stopped generator identities](RegOccDomain.lean). The proof does not construct Brownian motion or a probability space.

**Counting.** For any finite sorted list of n positive stationary rates, repetitions count if the successive derivatives vanish as in [Moments.Roots](MomentsNodes.lean). For any finite list of m distinct local minima or global optima, take n = 2m − 1 if zero is absent and n = 2m − 2 if zero is present, truncated below at zero. See [JunctionLinkRoots](JunctionLinkRoots.lean) and [Report](JunctionLinkReport.lean). The reported counts apply to each list and include existence of a complete finite list.

* For every integer k ≥ 0 such that d ≤ 2^k or e ≤ 2^k or K ≤ 4^k, n⁴ ≤ 10¹⁵ · 200000¹² K (1 + k)².
* Whenever d ≤ L or e ≤ L with L ≤ 1, n⁴ ≤ 4000000 · 200000⁴ (1 + K L²).

[HorizonMain](HorizonMain.lean) gives the stationary estimates. Taking the smallest allowed k for L = min(d,e) ≥ 1 gives order K^(1/4) √log(1 + min(K,L)). For L ≤ 1 use the second estimate. The constants here are deliberately loose. The comparison with logarithms is an elementary interpretation of the checked inequalities.

**First correction.** Put ε = K^(−1/8). In the class [Correct.Tree](CorrectTree.lean) take two distinct global minimizers a < r. For any coefficient u strictly below the constant, every such pair at sufficiently small ε has 9KL² > 2 + 9εu. For any v strictly above the constant and every sufficiently small positive ε, [Correct.Reference.Realized](CorrectReference.lean) supplies examples at equality with v in place of u, even with the longer arm length fixed in advance. [RealRestart.correction](../../real/Junction.lean) takes the constants by their fourth powers, 16√2/3645 for two positive optima and 64√2/10935 for a tie with zero. The lower comparison for the former applies to both types of pair. See [CorrectUniform](CorrectUniform.lean) and [CorrectRealize](CorrectRealize.lean). The separate [RegSharp](RegSharp.lean) proves sharpness of the split-dependent cutoff in either orientation.

## Reading the upper proof

1. The Reg and Arbor modules build path and arm solutions and their derivatives. Spec and Mesh modules derive the spectral estimates from the reflecting segments. A finite sum can be retained in a given window, leaving a controlled tail.
2. The Prism and Disk modules find a rate at which the derivative is large in relative terms. A tangent disk counts distant zeros. [DiskAnchor](DiskAnchor.lean) transfers a lower bound to a small real interval.
3. The Nimbus, Vapor and Condense modules remove poles from one chosen arm and then clear the sign changes in the residues of the other. [CondenseFinal](CondenseFinal.lean) gives an analytic part plus simple poles with one weak sign.
4. [TowerFinal](TowerFinal.lean) applies weighted Rolle and backwards integration to the product with the clearing polynomial. The sign condition bounds the remaining high derivative at and beyond its last zero. [HorizonEstimate](HorizonEstimate.lean) compares with the real interval. [HorizonTick](HorizonTick.lean) gives a count at each scale. [HorizonMesh](HorizonMesh.lean) and [HorizonCompact](HorizonCompact.lean) select the scale.

The written proof uses a different last step. The general lower construction prescribing many minima, the smooth inverse construction and the barrier estimates are outside these endpoints. This supplement gives no formal assertion of originality.
