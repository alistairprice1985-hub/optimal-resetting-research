# Reciprocal reflecting arm and contact obstruction

All theorem names below are in namespace `InverseArm`. The code uses Lean 4.28, Std and existing repository modules. The top-level results concern any ordered field with the given completeness and calculus interfaces. The notation matches correction.tex except that a,b denote the left and right contact rates, with b called R in the manuscript.

## Scope of the formalization

Use the cumulative mass coordinate u in [0,n], where n is the total reflecting-arm mass, and β = dx/du = 1/w. The scalar is Z = 1/ρ. The intended solution data are g = f/ρ and q(u) = ∫ᵤⁿ g, with q′ = −g and g′ = −rβq in this coordinate. The energy at rate s of a flux q with q(0)=1, q(n)=0 is ∫(q′²+sβq²).

There are three explicit interfaces.

* `Integral` gives an ordered linear integral on admissible functions on subintervals, additivity in the interval, exact integrals of constants and the identity, and closure including triangular tents. One can use piecewise continuous functions. `Quadratic` adds ∫₀ᵗ u² du = t³/3 for the endpoint comparison only.
* `Data` at a single rate r assumes positivity, β≥1/K, the cumulative formula for q, and the integrated square identities for q and g obtained from the spatial equations. The exact energy at r and upper bounds on Z(s) from the fixed flux and the trial flux q+tH are supplied. H is the triangular tent of height z on [0,2z]. The mixed term in the trial bound is 2t(s−r)∫βqH by the weak spatial equation. No rate derivatives occur in these inputs. `OnArm` supplies such data throughout [0,b].
* `Short.Curve` supplies the regularity of the value and derivative jets on the nonnegative axis. `Contacts` means J≥Z on [0,b] with equality and local minima of J−Z at a,b, 0≤a<b. This includes the right neighborhood condition at b. For a quotient J defined only near [0,b], one may extend it beyond that interval by a matching quadratic after some point strictly past b.

The code does not construct the integral, solve a spatial ODE, identify the stochastic process with a boundary problem or verify a particular path's quotient estimates. The hypotheses make these analytical inputs explicit.

## Checked estimates

1. `InverseArmTouch` proves a second derivative comparison with a moving quadratic competitor by applying a local minimum test and optimizing its scalar coefficient. `InverseArmIntegral` proves the integral square inequality and the tent area.
2. `InverseArmEnergy` derives the first derivative at positive rates by contact with the fixed flux, and proves I=Z−rZ′=∫g² including at zero. The spatial identities give rq²≤Kg², whence g≥v q for v≥0 and Kv²≤r. Integration against g gives 2I≥v. `Data.intercept` in `InverseArm` includes the root-free conclusion r≤4KI² and I>0.
3. `InverseArmTent` chooses 8zI=1. Then 2z≤n and q≥1/2 throughout the support of H. With L=∫βH, u=∫βqH, V=∫βH², it proves KL≥z², 2u≥L, V≤zL and 2u²≤−Z″(2z+rV). `InverseArmScale` and `InverseArm` give the explicit `Data.curvature` bound

       1 ≤ 2112 (−Z″) K² I³       (r > 0).

4. `InverseArmFlat` and `InverseArmZero` handle the one-sided derivative at zero, with β≤1 and `OnArm` on some [0,b], b>0. They derive g₀=1/n, q₀=1−u/n and Z(0)=1/n. The square identities imply gᵣ(u)²≤gᵣ(n)²+r and ngᵣ(n)≤1, hence q₀−qᵣ≤n²r. Writing Vᵣ=∫βqᵣ² gives V₀≤Vᵣ+2n³r. The resulting two-sided support proves `Data.initialSlope`, Z′(0)=V₀. `Data.initialCurvature` then proves the same 2112 estimate at zero.
5. `InverseArmSquare`, `InverseArmContact` and `InverseArmGap` formalize contact slopes, a point where J″≤Z″, contact localization from an affine curvature lower bound, and I(x)≤J(0)+xeb if J″≥−e. With σ>0 and Kσ²=1, `Contacts.secantCompare` gives the sharp secant estimate for 0<s<t, t²=b, in cleared form

       J(s²)/s² − J(t²)/t² ≥ σ(1/s−1/t).

   The proof differentiates in the square-root variable. `Contacts.gap` proves σ≤16896 C⁴ h⁴ when C≥1, 0<h≤1, J(0)≤Chσ, b≤Ch and J″≥−Ch². These are finite inequalities.
6. `InverseArmGrowth` derives the last three hypotheses with constant C³ from a positive nondecreasing prefactor Y. `Growth` assumes J(0)≤CσY(0), J″≥Y(2x−Ch) and, when 2x<Ch, the additional summand Y²/C in the latter lower bound. Evaluating the prefactor at the sign change bounds the whole product below by an affine function. `Growth.location` gives a+b≤Ch, `Growth.prefactor` gives Y(0)<C²h and `Growth.obstruction` gives σ≤16896 C¹² h⁴. Thus h must be at least a positive constant times K^(−1/8) under these bounds.
7. `InverseArmCoercive` proves strict increase of I and the necessary inequality `Contacts.coercive`

       1 ≤ 2112 e K² (J(0)+e b²)³       when J″≥−e, e≥0.

   With ε=K^(−1/8), J(0)=O(ε⁵) and e=O(ε²), this rules out b=O(ε²) because the right side would be O(ε). That asymptotic interpretation is external to Lean.
8. `InverseArmRamp` and `InverseArmEndpoint` give the stronger bound at a zero tie. The extra `RampTrial` input is the energy upper bound at b from the competitor (1−u/t)₊, where 0<t≤n. `rampGain` proves the sharp difference in the potential terms by separating the density floor from its nonnegative remainder. `Contacts.endpoint` proves J(0)=1/n and, in cleared form,

       J′(0) − (J(b)−J(0))/b ≥ (n−t)/(3K) − (1/t−1/n)/b.

   Taking t=τn gives the trial penalty in correction.tex.

Obtaining optimized limiting constants from the last comparisons, and constructing trees approaching them, are outside this verification. See shape-test.md for the separate finite sufficient criterion.

## Local check

From this directory with ShortUnique and Universal and their dependencies compiled, run

    export LEAN_PATH=.:../../restart
    for name in Touch Integral Energy Tent Scale '' Square Contact Gap Growth Coercive Flat Zero Ramp Endpoint
    do
      file="InverseArm$name"
      lean -j 2 -o "$file.olean" "$file.lean" || exit 1
    done

The modules print axiom dependencies at the endpoints. Only standard Lean axioms occur.
