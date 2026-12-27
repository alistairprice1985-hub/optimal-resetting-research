import CoreIntegralParts

/-!
A quantitative obstruction to endpoint balance. All integrals here are
Lebesgue integrals over the positive half-line. We allow arbitrary tests
with the stated derivative, interpolation, decay, and moment properties.
-/
noncomputable section
open MeasureTheory Set Topology Filter
namespace BrownianSpan.Layout
open BrownianSpan.Obstruction

variable {n : ℕ} (d : Layout n) {a C : ℝ} {U W : ℝ → ℝ}

/-- Integrated CDF comparison. -/
theorem weightedGain (ha : 0 < a) (lo : ∀ i, a ≤ d.x i)
    (cdf : ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2))
    (hu : U a = 1) (cu : Continuous U)
    (hc : ConvexOn ℝ (Icc 0 a) (fun x => 1 - U x))
    (pos : ∀ t, a ≤ t → 0 ≤ U t)
    (iu : IntegrableOn U (Ioi 0))
    (ix : IntegrableOn (fun t => t*U t) (Ioi 0)) :
    a^3/6 ≤
      2 * (∫ t in Ioi 0, d.clipped t * (t*U t)) -
      a * (∫ t in Ioi 0, d.clipped t * U t) -
      (d.meanSite-a/2) * (∫ t in Ioi 0, d.past t * U t) := by
  let D := d.meanSite-a/2
  let F := fun t => 2*(d.clipped t*(t*U t)) - a*(d.clipped t*U t) - D*(d.past t*U t)
  have i := (d.clippedInt ix).const_mul 2
  have j := (d.clippedInt iu).const_mul a
  have k := (d.pastInt iu).const_mul D
  have ij : IntegrableOn
      (fun t => 2*(d.clipped t*(t*U t)) - a*(d.clipped t*U t)) (Ioi 0) := i.sub j
  have f : IntegrableOn F (Ioi 0) := ij.sub k
  have e₁ : a^3/6 ≤ ∫ t in Ioc 0 a, F t := by
    have eq : (∫ t in Ioc 0 a, F t) = ∫ t in (0:ℝ)..a, (2*t-a)*t*U t := by
      rw [intervalIntegral.integral_of_le ha.le,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      obtain ⟨r,g⟩ := d.belowFirst lo ht.2
      simp only [F,r,g]
      ring
    rw [eq]
    exact segmentGain ha hu cu hc
  have e₂ : 0 ≤ ∫ t in Ioi a, F t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact sub_nonneg.mpr (d.tailSign ha lo cdf pos (le_of_lt ht))
  have total : a^3/6 ≤ ∫ t in Ioi 0, F t := by
    rw [splitIntegral ha f]
    exact le_add_of_le_of_nonneg e₁ e₂
  unfold F at total
  rw [integral_sub ij k,integral_sub i j,integral_const_mul,integral_const_mul,
    integral_const_mul] at total
  exact total

/-- Integrability is part of exactness, to exclude any use of
the default integral outside the space of integrable functions. -/
structure ExactTest (C : ℝ) (U : ℝ → ℝ) : Prop where
  int : IntegrableOn U (Ioi 0)
  quad : (∫ t in Ioi 0, d.clipped t*U t) = C * ∑ i, d.p i * U (d.x i)

/-- Section 6 with the three quadrature tests as inputs. -/
theorem obstruction (ha : 0 < a) (lo : ∀ i, a ≤ d.x i)
    (cdf : ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2))
    (hu : U a = 1) (cu : Continuous U)
    (hc : ConvexOn ℝ (Icc 0 a) (fun x => 1 - U x))
    (pos : ∀ t, a ≤ t → 0 ≤ U t)
    (inter : ∀ i, U (d.x i) = 1)
    (der : ∀ x, HasDerivAt (fun t => t*U t) (U x-W x) x)
    (decay : Tendsto (fun t => t*U t) atTop (𝓝 0))
    (u : d.ExactTest C U)
    (v : d.ExactTest C (fun t => t*U t))
    (w : d.ExactTest C W) :
    0 < a^3/(6*(d.meanSite-a/2)) ∧
    a^3/(6*(d.meanSite-a/2)) ≤ C * ∑ i, d.p i * W (d.x i) := by
  have hp : 0 < d.meanSite-a/2 := by linarith only [d.lowerMean lo,ha]
  have eq₀ : (∫ t in Ioi 0, d.clipped t * U t) = C := by
    rw [u.quad]; simp only [inter,mul_one,d.total]
  have eq₁ : (∫ t in Ioi 0, d.clipped t * (t*U t)) = C*d.meanSite := by
    rw [v.quad]; simp only [inter,mul_one,meanSite]
  have eq₂ := d.dilation u.int w.int der decay
  rw [eq₀,w.quad] at eq₂
  have g := d.weightedGain ha lo cdf hu cu hc pos u.int v.int
  rw [eq₀,eq₁,show (∫ t in Ioi 0, d.past t * U t) =
    2*C-C * ∑ i, d.p i * W (d.x i) by linarith only [eq₂]] at g
  refine ⟨by positivity,?_⟩
  rw [←div_div,div_le_iff₀ hp]
  linarith only [g]

#print axioms weightedGain
#print axioms obstruction
end BrownianSpan.Layout
