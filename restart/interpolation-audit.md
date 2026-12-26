# Audit of the single-generator theorem

I found no algebraic error in the stated theorem. With y = r + 2 and E = 1/ε, the numerator before division by 1+r is D−εrP. At −1 its value is (a−1)+εP(−1)=0. Dividing by y−1 and then extracting coefficients in the serial basis gives an affine map, including at d = 1. The displayed z identity has the required prefactor z(1−z). In the absolute coefficient norm the perturbation is bounded by 12ε 2^d/(1−ε). After multiplication by 2^d this is at most 192/255 for d ≥ 2, with the maximum at d = 2, and 48/255 at d = 1 with the separate ε. Thus the bound is strict at both small orders.

The positive coefficients ensure A(r)>0 on the nonnegative axis because each summand of the cleared serial basis is positive there. No prescribed finite crossing can disappear by cancellation. Repeating each positive knot twice makes a global minimum at level one. An unpaired zero knot gives the boundary minimum, and even multiplicity at each interior minimum gives the claimed lower bound. The compact limiting profile for the alternative powers has only one minimizer since its derivative is proportional to x^(j−1)(d x^(d−j)−j).

## Reproduction

Run `python3 check_interpolation.py` from this directory. The checker uses integer arithmetic, synthetic division in y and reconstruction in the original r coordinate. It verifies polynomial identities coefficient by coefficient, with no floating-point evaluations. It also checks normalization, strict positivity and affine interpolation of signed polynomial controls. Knots include repeated zeros, repeated positive points, scales of 10^100 and 10^−100, and individual stress tests at d = 1. Unbounded **finite** knots are covered by the norm argument. Infinity itself is not a prescribed knot.

For a whole-polytope test put x_i = (−1)^(d+i) p_i for each coefficient. The feasible region has sum x_i = 1 and sum |x_i| ≤ 3. It equals 2Δ−Δ for the probability simplex Δ. In fact the positive and negative parts have masses 1+s and s with s ≤ 1. Add the same nonnegative vector of mass 1−s to both parts, then halve the first part. The converse follows from the triangle inequality. Therefore the minimum of any affine weight on this entire region is twice its minimum over simplex vertices minus its maximum over those vertices. The checker uses this formula without sampling the region.

The test includes d = 1 through 32 and 40, 48, 64, 80, 96 and 128. This finite verification supplements the general algebraic proof and does not constitute independent human review or a complete Lean formalization.

Observed result: 1,402 exact polynomial identities passed across 38 orders, including N = 2 and N = 129. Every tested order passed strict positivity on the whole coefficient polytope.
