# From transfer data to the fourth-power bound

`BridgeFull.lean` proves `Bridge.full`. For any finite sorted list of positive stationary rates with multiplicities encoded by `Moments.Roots`, its length satisfies

\[
 n^4\le 10^{15} A^{12} K D^2 .
\]

The proof is conditional on the data below over a complete ordered field. In particular it does **not** prove that every measurable speed density supplies these data. The kernel reports only `propext`, `Classical.choice` and `Quot.sound` as axioms. The files use Std and previously checked local modules.

## What the reduction proves

* `SpectrumData.spectrum` obtains the first three reciprocal-eigenvalue lower bounds by killing at most two projections of a three-dimensional trial space. The energy and weighted mass constants correspond to three disjoint copies of the parabola \(6s(1-s)\) on thirds of the longer path segment. The first-coefficient estimate controls the whole reciprocal trace. `RealData.transfer` derives the energy derivatives by differentiating at contact with affine upper bounds. The crossing and the cutoff of the given rate list then follow from the earlier high-rate proof.
* The spectral variable on the complex side is \(t=Kr\), the reference point is \(Z^2=Kr_*\), and the model mean is \(M(t/K)\) in original time units. With the original transfer entries evaluated at \(t/K\), use the original offset \(P\), entries \(S,V\), and \(W/K\), with each arm equal to \(\rho_i(t/K)\). A pole \(\mu\) in these coordinates carries as mass its contribution at \(Z^2\), not its residue. The separate real-rate inputs use the unscaled rate. Modes with zero weight can be included.
* Complex numbers are coordinate pairs. The scalar norm is constructed from completeness. `Germ` is a finite sequence of local divided differences ending in a continuous function in a neighborhood. The proof develops sums, products, composition, restriction to the axis and derivative uniqueness. `Raw.path` identifies the derivative on the real axis from the **values** of the transfer mean and the moment ladder. It uses the first two local divided differences to produce a bounded quadratic remainder. The outer function is the squared modulus of \(Z^2\partial_t M(t/K)/M(r_*)\) evaluated at \(t=z^2\). The translated Cauchy charts, chain rule, outer growth and trace in `DiskProof.Outer` are proved.
* For each positive cut scale \(t\le Z/4\) in the square-root plane, `Blocks.partition` cuts both spectra at \(100t^2\). It derives the mesh product bound from a ramp test or unit interval estimate, the cell restriction by a gradient square test, and the global Rayleigh estimate by summing diagonal modal energies. It selects the common subdivision count by completeness. The earlier rank argument applies to this partition.
* `Tails.lift` telescopes the simple pole recurrence into a polynomial plus the clearing product times the omitted tail. `Raw.lift` constructs the resulting extension \(J=QM\) from both arms, including coincident poles. Its uniform bound follows first away from the real axis, then on the axis by continuity. The inner function is constructed as the squared modulus of the normalized Wronskian \(QJ'-Q'J\) at the squared argument. Uniqueness of the derivative proves equality with the cleared outer function on the slit plane. The two spectra are concatenated without assuming distinct poles. `Lift.inner` supplies the comparison, trace, boundary continuity and two Cauchy charts required in `DiskProof.Inner`.
* For a slow arm, `PhysicalLow.small` converts series, spatial tests and survival integrals into the low-rate obstruction. `Detection.interior` moves a witness near \(a^2\) to the positive-real-part square root near \(a\), proves the polynomial normalization on the counting disk and supplies the real trace and Taylor data. `Long.bound` handles either the first derivative or the auxiliary derivative through the weighted Rolle argument.
* The slow case in the earlier `DiskProof.full` required \(a\ge 1/1024\). Such a numerical lower bound is not automatic if the second anchor is chosen very small. `BridgeFlexible` proves the weighted-count step with \(A^2a\ge1\) and budgets \(A^2\) and \(A^2D\) instead of \(A^3\) and \(A^3D\). The extra factor \(A^2\) in the squared count absorbs the reciprocal anchor. This works for an arbitrarily small fixed positive anchor by increasing the absolute constant \(A\). For this reason the endpoint reuses the disk results directly instead of invoking `DiskProof.full` as a black box.

## Inputs still needed for a physical realization

1. The normalized real derivative ladder, the Dirichlet product expansion and its slope, the first-coefficient comparisons, and the trial-space Gram and complementary spectral inequalities. `RealData` requires the ordinary transfer identity through second derivatives, the variational majorants with contact, and positive spectral mixture formulas.
2. At a crossing, `Reference` and `Raw` require path product representations and nonnegative power series, the normalized real and complex modal formulas, agreement of the computed mean with the real values, and local analytic regularity of path entries and slit-plane arm sums. Regularity of the omitted tail where its denominators stay away from zero is also an input. Analyticity of the **cleared product** is proved from those inputs. `Limit` requires arbitrarily accurate finite partial sums, which ordinary convergence implies.
3. In the gap alternative, the ordered discrete arm spectra must escape to infinity and obey \(A^2\mu_0\ge1\). `Blocks` assumes a cover by at most \(AD\) blocks, cell subdivisions of equal combined measure, ramp test data, linear evaluations, diagonal integral identities and the maximum-point gradient tests. Existence of the subdivisions and the integral identities is not formalized.
4. In the slow alternative, `PhysicalLow` assumes the survival renewal identity, positivity, moment and integral formulas, a survival comparison, and small-rate path and arm data. `Detection` still requires an analytic scalar function in the squared variable with a polynomial envelope and a lower witness at distance at most \(a^2/4\) from \(a^2\). Specifically the envelope is \(L(1+|z|)^k\) for \(\Re z\ge a/4, |z|\le2Z\), and the squared witness pays \(L^2\) up to \(2^p\), with \(p+5k\le A^2D\). The transfer estimates producing this lower witness, particularly amplification of the side pole, remain outside Lean. The direct detector has axis values proportional to the first derivative. The auxiliary detector has axis values proportional to \(S M''+2S'M'\) and needs the normalized ladder for \(S\) and \(S\ge1\).
5. The geometric choice of \(A,D\), the validity of at least one alternative from diffusion theory, and conversion from a stationary-rate count to counts of the different kinds of wells are separate mathematical steps.

## Build

Use Lean 4.28.0 with `LEAN_PATH=.:../../restart` in this directory. After `DiskFull HighH HighHalf HighInput MomentsRenewal` and their dependencies, a topological order is

```text
BridgeBase BridgeComplex BridgeGerm BridgeTaylor BridgeDerivative
BridgeSum BridgeArm BridgePath BridgeGeometry BridgePole BridgeJ BridgeExtension
BridgeAnalytic BridgeOuter BridgeClear BridgeUnique BridgeWronskian
BridgeFamily BridgeReal BridgeRaw BridgeCharts BridgeInner
BridgeSpectrum BridgeMesh BridgePartition BridgeEnergy BridgeModel BridgeSurvival
BridgeFlexible BridgeRoot BridgeEnvelope BridgeDetection BridgeLong BridgeFull
```

Use `lean -j 1 -o "$name.olean" "$name.lean"` for each module. The final file includes `#print axioms full`.
