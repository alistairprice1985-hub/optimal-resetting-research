# Low-rate scalar estimates for the Y-tree

The files use Lean 4.28.0 and Std. Run in this directory with that
version of Lean on PATH.

```sh
export LEAN_PATH=.:../../restart
for name in LowBase LowArm LowSeries LowMean LowCross Low
do
  lean -o "$name.olean" "$name.lean" || exit 1
done
```

Each module was checked in Lean. The five axiom reports in Low.lean
list only propext, Classical.choice and Quot.sound.

## Checked consequences

All theorems are in namespace YLow. The main statements use a linearly
ordered field. A Jet has fields v, d, dd for the value and first two
ordinary derivatives at one fixed rate. The definitions add and times
implement the jet sum and product rules. The jet mean is formed as
P + S x + (V + W r x)y where x and y stand for the two arm responses
ρ₁ and ρ₂. The rate jet is (r,1,0).

* LowBase proves intervalCross, the bound
  360(M₀″+2λM₀′) ≥ 1 for M₀=P+Sx and λS=S′ under the stated
  derivative signs, 360P″ ≥ 1, and the spectral moment inequality.
  YLow.intervalUp yields M₀″ > 0 at
  stationarity without a small-rate restriction.
* LowMean proves stationaryEstimate and massBounds. Its auxiliary
  maximum is max(x,cy), so no fractional powers are needed.
  The resulting cubic bounds hold for x³ and c y³ separately.
  YLow.weightedMass recovers x < 30K and z y < 30K given z³=c.
* LowCross bounds the derivatives of U=V+rWx. It controls the arm
  term by completing a square with 126K, avoiding division by y.
  The proof applies to a missing arm with the zero jet.
* YLow.low takes the scalar path and arm inequalities, K ≥ 1,
  r ≥ 0, rK ≤ 1, c in [0,1], and a zero first derivative. It proves
  x < 30K, c y³ < (30K)³, −x′ < 8000K², and M ≤ 4000K.
  When M″ ≤ 0 it also proves y < 40K and 10¹² c K³ ≥ 1.
* YLow.lowFromData derives both bounds needed by the spectral-gap
  argument from more primitive data for positive r. It uses the
  following two reductions.

## Inputs to the reductions

LowSeries represents a nonnegative series by its partial sums and
least upper bound. Dominated z B requires a termwise majorant with
first term at most B/2 and each next term at most half its predecessor.
The induction in seriesBound proves 0 ≤ z ≤ B. For C and S the
segment data require this on the remainder after the constant term
and on the first derivative. For P use the full value and first
derivative. Offset also takes a lower bound on the third coefficient
of C and its contribution to P″. The pathFromSeries proof derives
the scalar path estimates including the products V=C_b S_c and
W=S_b S_c. The intended geometric majorants follow from the
constant-speed series with Kr ≤ 1. For example the terms of the
differentiated cosh majorant are bounded by K n/(2n)! for n ≥ 1.

LowArm takes two positivity properties. Spectral says that every
quadratic nonnegative on 0 ≤ t, rt ≤ 1 has nonnegative expectation
against moments (x,−x′,x″/2). The intended positive measure is the
spectral measure of the arm Green operator at the constant function,
weighted by (1+rλ)⁻¹ and mapped by t=λ/(1+rλ). The proof uses
the polynomial (x′+tx)² and linear tests. Spatial takes L=x/K and
a tail F(t) with x−F(t) ≤ Kt on [0,L]. It requires −x′ to bound
the explicit integral of any quadratic minorant of F² on that
interval. The proof tests (x−Kt)² and derives x³ ≤ 3K(−x′).
The intended F is the integral of w f from t to the reflecting tip.

## Boundary of the formal result

The analytic identification of these data with the diffusion remains
a manuscript argument. This includes the backward equation, the
spectral and spatial representations, the factorial majorants and
convergence of the Taylor series, and the identification of jet
operations with differentiation of actual functions. No real-analysis
library is used here. These files establish the conditional pointwise
inequalities. They do not prove the complex zero count or the
construction of prescribed global minima.
