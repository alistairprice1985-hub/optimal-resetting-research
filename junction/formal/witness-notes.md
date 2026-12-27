# Lower witnesses for slow arms

The Lean 4.28 Std endpoint `Witness.certified` proves
`(n:R)^4 ≤ 1000000000000000*A^12*K*D^2` from the assumptions in
`WitnessCertified.lean`. The intermediate `Witness.full` accepts polynomial
growth and a wide background bound directly. Both replace the assumed
complex lower witness in the slow alternatives of `Bridge.full`.
`WitnessStar` imports the main endpoint and a separate deterministic
construction of the moment certificate.

## An alternative proof using finite Taylor coefficients

Set t = Kr, m(t) = M(t/K)/K and center s = a², equal to 1/32000 for
the direct case and 1/1024000 for the remote case. Work with coefficients
of f(s−4sz), so fᵢ = (−4s)ⁱ f⁽ⁱ⁾(s)/i!. No convergence at z = 1 is needed.
Take N = h + 2p + 12, with X ≤ 2ʰ, h ≤ AD, p ≤ A.

* Repeatedly subtract the center value, divide by the displacement,
  and extend at the center using the local expansion. The maximum principle
  gives |fᵢ| ≤ B(8s/r)ⁱ for a bound B on the disk of radius r. A finite
  Taylor argument on the real line identifies these coefficients with the
  derivative ladder, even if only real part agreement is available there.
  The absence of a witness L² ≤ 2^(p+12N)|f(u)|² on |u−s| ≤ s/4, given
  L² ≤ 2ᵖE², implies |fᵢ| ≤ E 2^(−i) through N.
* A multiplier with constant term d₀ ≤ 2 and absolute tail sum through
  N at most d₀−1/4 multiplies coefficient sup norms by at most 4.
  Triangular inversion costs at most 4 as well. In particular, modulus
  distance ≤ 1/16 from one on the disk of radius 12s suffices by the
  geometric series with ratio 2/3.
* In the direct case f = m′. Write H = s m. The transfer cap gives
  0 ≤ H₀ ≤ 1/8. Small detector coefficients give
  |Hᵢ₊₁| ≤ 4s² E 2^(−i), with 128·4s²E ≤ 1. Thus 1+(1−4z)H
  satisfies the multiplier test. The renewal identity gives coefficient
  bounds of 4 for s g = H/(1+(1−4z)H). These contradict 2ᴺ ≤ 2X(s g)[N]
  at order N, since 2ᴺ > 8X.
* In the remote case write J and G for the full and interval detectors
  divided by B*, α = c/B*, V = α U p₂. The equation is
  S V″ + 2 S′ V′ = J − G in t. The interval normalization is G₀+α = 1.
  The real mode bounds give |V₀|, |V₁| ≤ B and |J₀−G₀| ≤ α H₀,
  where H₀ here denotes a scalar cost. Hence |J₀| ≤ E ≤ 1/2 implies
  1 ≤ 2α(1+H₀). A wide disk bound for G gives |Gᵢ| ≤ B.
  S and U pass the multiplier test by the positive transfer series,
  first-arm gap and energy estimates. Set W = S²(−4s V′).
  Then (i+1)Wᵢ₊₁ is coefficient i of (4s)² S(J−G). Its initial value
  and these identities give sup norm ≤ 8B for W. Divide twice by S,
  undo the derivative shift, and divide by U to bound the coefficients
  of α p₂ by 512B. The order N moment lower bound now contradicts
  2ᴺ > 2048sXB(1+H₀). This proof uses no analytic integration of J.
* The geometric costs B, 1+H₀ ≤ 2ᵖ and p+12N+5k ≤ A²D feed the
  disk count. The stronger endpoint sets k = 380. It derives the
  detector bound C^380(1+|ζ|)^380 from path-product representations,
  positive series, energy and partial fractions for the arm jets at
  t = ζ². For the remote case the normalized square expansion uses
  two Taylor remainders of S and center charges. The same proof bounds
  G on its wider disk. Constants here are deliberately loose. The
  condition (C^380)² ≤ 2ᵖ E² may require A much larger than 12800.

## Two routes to the needed moment

`Probe.moment` uses monotone homogeneous integration at order N, exponential
moment recursion and the inequality x exp(−st) ≤ X q(t). In the first
case x = 1 and X includes the unit path length. In the second, x may be
any positive distance before the peak. `probeArm` uses positivity of the
Volterra correction to bound the integrated survival coefficient above
by x times the admittance coefficient. No limiting derivative at x = 0
is required.

There is also a deterministic elliptic route. Let u₀ = 1 and let uᵢ₊₁
be the signed, factorial-normalized coefficient at order i of the
killed resolvent of 1. Thus −uᵢ₊₁″ = v(uᵢ−s uᵢ₊₁), v = w/K. For a
nonnegative barrier h ≤ 1 satisfying −h″ = μ v h, μ ≤ s, the comparison
(2s)ⁱ uᵢ ≥ h propagates from the boundary and the previous order.
At a negative minimum of (2s)ⁱ⁺¹ uᵢ₊₁ − h the forcing is strictly
positive. On an incident star average the integrated ODE over outgoing
edges at equal short radii. Kirchhoff cancels the slopes. The triangular
kernel has positive mass, which contradicts minimality. This handles
vertices, Neumann ends and measurable v without pointwise second
derivatives. `Star.cell` derives the local estimates from the integral
identities and continuity of the two forcing terms after the common
factor v is absorbed into the measure.

Apply the comparison first on the slow segment with the principal
eigenfunction of maximum one and then on the path to that peak with
the affine harmonic function k, extended constantly on unused branches.
The peak boundary data for the second comparison come from the first.
At the sample X k = x and u[N+1] ≤ x g[N], giving
1 ≤ X (2s)^(N+1) g[N], here g[N] is unscaled. `Resolvent.moment` proves
this directly. `Resolvent.probe` packages it for the existing interface
via a one-point quadrature with the exact exponential masses. This is
a numerical certificate and makes no assertion about a stochastic law.

## Scope

This remains a conditional theorem. The hypotheses include completeness,
real ladders, the crossing spectrum and real transfer data, the raw
complex transfer series and regularity, and the gap or slow alternative
with its scales, costs and low-rate data. In the slow cases one supplies
the detector's finite germs and real-axis identities, positive path
expansions, mode representations and energy bounds, and the applicable
moment input. The remote expansion also requires the square identity,
normalized center charges and primitive jet and remainder comparisons.
The pointwise decompositions in `Components` need not be witnessed by
the same auxiliary objects at every point. Verification of these data
for arbitrary measurable speeds, including existence of the eigenfunction,
the compact extrema, local integrated identities and sample comparison
in the deterministic route, remains outside this formalization.
No theorem here constructs the physical graph or verifies all these
assumptions for a single arbitrary speed from first principles.

## Build

From this directory after BridgeFull and its dependencies, with the Lean
4.28 binary on PATH, use the following order.

```sh
export LEAN_PATH=.:../../restart
for name in WitnessBound WitnessStable WitnessScale WitnessOperator WitnessFlux \
  WitnessProbe WitnessInverse WitnessDivide WitnessCauchy WitnessLarge \
  WitnessQuiet WitnessDen WitnessFirst WitnessSecond WitnessBudget \
  WitnessHorner WitnessJets WitnessMatch WitnessRescale WitnessDirect \
  WitnessShape WitnessMultiplier WitnessBackground WitnessInitial WitnessSide \
  WitnessFull WitnessCost WitnessRemainder WitnessSquare WitnessGrowth \
  WitnessRegion WitnessSpectral WitnessEntry WitnessExpansion WitnessEnvelope \
  WitnessCertified WitnessCell WitnessResolvent WitnessStar
do
  lean -j 1 -o "$name.olean" "$name.lean" || exit 1
done
```

The printed dependencies for the count and comparison theorems are
`propext`, `Classical.choice`, and `Quot.sound`.
