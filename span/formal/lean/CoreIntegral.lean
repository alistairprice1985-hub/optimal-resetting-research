import GapTruncated
import Mathlib.Analysis.Convex.Deriv

/-!
The contribution from the interval below the first atom.
Pair each point x with a-x before integrating.  The signed factor U need
not be positive on this interval.
-/
noncomputable section
open Set MeasureTheory
namespace BrownianSpan.Obstruction

variable {a : ℝ} {U : ℝ → ℝ}

theorem reflection (ha : 0 < a) (hu : U a = 1)
    (hc : ConvexOn ℝ (Icc 0 a) (fun x => 1 - U x))
    {x : ℝ} (p : 0 ≤ x) (q : x ≤ a-x) :
    (2*x-a)^2 ≤ (2*x-a)*x*U x + (2*(a-x)-a)*(a-x)*U (a-x) := by
  have hpos : 0 < a - x := by linarith
  have hx : x ∈ Icc 0 a := ⟨p, by linarith⟩
  have hey : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  have d : 0 ≤ a-2*x := by linarith
  have hc' := hc.2 hx hey (div_nonneg p hpos.le) (div_nonneg d hpos.le)
    (by field_simp; ring)
  simp only [smul_eq_mul, hu, sub_self, mul_zero, add_zero] at hc'
  rw [show x / (a - x) * x + (a - 2*x)/(a - x)*a = a-x by
      field_simp; ring, div_mul_eq_mul_div] at hc'
  have k := (le_div_iff₀ hpos).mp hc'
  nlinarith only [mul_le_mul_of_nonneg_left k d]

theorem segmentGain (ha : 0 < a) (hu : U a = 1) (cu : Continuous U)
    (hc : ConvexOn ℝ (Icc 0 a) (fun x => 1 - U x)) :
    a^3/6 ≤ ∫ x in (0:ℝ)..a, (2*x-a)*x*U x := by
  let f := fun x => (2*x-a)*x*U x
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous (fun x => f (a-x)) := by fun_prop
  have cq : Continuous (fun x : ℝ => (2*x-a)^2) := by fun_prop
  have h : ∀ x ∈ Icc (0:ℝ) a, (2*x-a)^2 ≤ f x + f (a-x) := by
    intro x hx
    rcases le_total x (a-x) with z|z
    · exact reflection ha hu hc hx.1 z
    · have e := reflection ha hu hc (sub_nonneg.mpr hx.2) (show a-x ≤ a-(a-x) by linarith)
      rw [sub_sub_cancel] at e
      rw [add_comm,show (2*x-a)^2 = (2*(a-x)-a)^2 by ring]
      exact e
  have hf := cf.intervalIntegrable (μ := volume) 0 a
  have hg := cg.intervalIntegrable (μ := volume) 0 a
  have hq := cq.intervalIntegrable (μ := volume) 0 a
  have hle := intervalIntegral.integral_mono_on ha.le hq (hf.add hg) h
  have dr (x : ℝ) : HasDerivAt (fun t : ℝ => (2*t-a)^3/6) ((2*x-a)^2) x := by
    convert ((((hasDerivAt_id' x).const_mul 2).sub_const a).pow 3).div_const 6 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dr x) hq,
    intervalIntegral.integral_add hf hg, intervalIntegral.integral_comp_sub_left f,
    sub_self, sub_zero] at hle
  change a^3/6 ≤ ∫ x in (0:ℝ)..a, f x
  linarith only [hle]

#print axioms segmentGain
end BrownianSpan.Obstruction
