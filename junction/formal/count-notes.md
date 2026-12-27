# Conditional counting theorem

In Lean 4.28.0 with Std, `Count.upper` proves
\[
 n^4\le 10^{15} A^{12} K D^2 .
\]
Here \(n\) counts a finite ordered selection of positive stationary rates with multiplicity. The ambient ordered field satisfies the least upper bound property on the unit interval. \(A\ge1\) bounds the input constants and \(D\ge1\) represents the logarithmic length factor. The constant is deliberately loose. In Lean, \(b\) is the rate cutoff, \(Z=\sqrt{Kb}\) is the scaled center and \(m_j=(-1)^j M^{(j)}/j!\) uses the original rate.

## What Lean checks

- Count and CountDisk convert product lower bounds into additive weights by grouping factors. With \(r=Z-a/4\) and \(|w-a|\le a/4\), real coordinates for \(w\) give \(1-|\mathcal B_z(w)|^2\ge a/(40z)\) for \(a\le z\le Z\). CountWeights proves the two-weight inequality directly from a sum of squares.
- CountRolle and CountShift construct an interlacing list with repeated roots. The normalized derivative sequence of \(-S^2M'\) retains the stationary zeros. Its first shift represents \(S(SM''+2S'M')\) up to order-dependent factors. The checked real Rolle theorem comes from MomentsCalc. Square roots of the resulting nodes exist by compact minimization.
- CountSmall and CountSplit partition the given root list at the scaled threshold \(a\), apply MomentsLow to its initial part, and bound that part by \(n_{\rm low}^4\le663552K\). The other part satisfies \(n_{\rm band}^2\le400000 A^6 ZD\) using either set of products.
- CountRank, CountCell and CountGap treat the gap case. Linear elimination and cell inequalities bound the dimension of the spectral subspace by the number of cells. The proof uses a common cell count per block. It balances the two contributions using \(16t^2 D=Z\), \(t=\tau\sqrt K\).
- CountUpper combines the alternatives using \(Z^2\le384K\). The reported logical dependencies are propext, Classical.choice and Quot.sound.

## What remains an input

The proposition `Count.Analytic` gives the precise alternatives. In the slow case the Jensen product of \(1-z_i/Z\) is at least \(2^{-p}\) for some integer \(p\le A^3\). The product of squared Blaschke moduli at a near-threshold anchor is at least \(2^{-q}\) for \(q\le A^3 D\), for the original or shifted function. The path, survival and moment data are those of MomentsLow. In the gap case the pole-cleared estimate \(nt\le A(Z+tN)\) is assumed along with spectral data for the \(N\) modes through scaled frequency \(10t\). The mesh data include linear evaluations, the Rayleigh inequality, the local interval bound, equal allocation, and at most \(AD\) blocks.

Identifying the diffusion with the formal inputs, the complex analytic estimates giving the products or pole-cleared inequality, existence of the spectral and interval data, the rate cutoff, and uniform choices of \(A,D\) are manuscript arguments. The converse construction is outside this proof.

After building MomentsLow and its dependencies with Compact and Upper on the search path, use the order below in this directory.

~~~sh
export LEAN_PATH=.:../../restart
for m in Count CountDisk CountWeights CountRolle CountShift CountSmall CountRank CountCell CountGap CountSplit CountUpper
do
  lean -j 2 -o "$m.olean" "$m.lean" || exit 1
done
~~~
