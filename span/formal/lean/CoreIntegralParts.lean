import CoreIntegralWeights

/-!
The integration by parts identity for a clipped weight. The kink and
the improper endpoint are treated separately, for each physical atom.
-/
noncomputable section
open MeasureTheory Set Topology Filter
namespace BrownianSpan.Obstruction

theorem atomParts {b : ℝ} (hb : 0 < b) {U W : ℝ → ℝ}
    (hu : IntegrableOn U (Ioi 0)) (hw : IntegrableOn W (Ioi 0))
    (d : ∀ x, HasDerivAt (fun t => t*U t) (U x-W x) x)
    (decay : Tendsto (fun t => t*U t) atTop (𝓝 0)) :
    (∫ t in Ioi 0, min t b * W t) =
      2 * (∫ t in Ioi 0, min t b * U t) -
        (∫ t in Ioi 0, (if b ≤ t then b else 0)*U t) := by
  let F := fun t => 2*(min t b*U t) - min t b*W t - (if b ≤ t then b else 0)*U t
  have i := clipIntegrable hb hu
  have j := clipIntegrable hb hw
  have k := stepIntegrable b hu
  have ij : IntegrableOn (fun t => 2*(min t b*U t)-min t b*W t) (Ioi 0) :=
    (i.const_mul 2).sub j
  have f : IntegrableOn F (Ioi 0) := ((i.const_mul 2).sub j).sub k
  have e₁ : (∫ t in Ioc 0 b, F t) = b*(b*U b) := by
    let D := fun t => 2*(t*U t)-t*W t
    have j₁ : IntegrableOn D (Ioc 0 b) := by
      have e : EqOn D (fun t => 2*(min t b*U t)-min t b*W t) (Ioc 0 b) := by
        intro t ht
        simp only [D,min_eq_left ht.2]
      exact (ij.mono_set Ioc_subset_Ioi_self).congr_fun
        e.symm measurableSet_Ioc
    have d₁ (t : ℝ) : HasDerivAt (fun x => x*(x*U x)) (D t) t := by
      convert (hasDerivAt_id' t).mul (d t) using 1
      unfold D
      ring
    have eq : (∫ t in Ioc 0 b, F t) = ∫ t in Ioc 0 b, D t := by
      rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp [F,D,min_eq_left ht.2.le,not_le.mpr ht.2]
    rw [eq,←intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d₁ t)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr j₁)]
    ring
  have e₂ : (∫ t in Ioi b, F t) = -(b*(b*U b)) := by
    have eq : (∫ t in Ioi b, F t) = ∫ t in Ioi b, b*(U t-W t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : b ≤ t := le_of_lt ht
      simp only [F,if_pos ht',min_eq_right ht']
      ring
    have u : IntegrableOn (fun t => b * (U t - W t)) (Ioi 0) := (hu.sub hw).const_mul b
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=b)
      (fun t _ => (d t).const_mul b)
      (u.mono_set (Ioi_subset_Ioi hb.le))
      (decay.const_mul b)
    rw [eq,h]
    ring
  have zero : (∫ t in Ioi 0, F t) = 0 := by
    rw [splitIntegral hb f,e₁,e₂,add_neg_cancel]
  unfold F at zero
  rw [integral_sub ij k,integral_sub (i.const_mul 2) j,
    integral_const_mul] at zero
  linarith only [zero]

end BrownianSpan.Obstruction

namespace BrownianSpan.Layout
open BrownianSpan.Obstruction

theorem dilation {n : ℕ} (d : Layout n) {U W : ℝ → ℝ}
    (hu : IntegrableOn U (Ioi 0)) (hw : IntegrableOn W (Ioi 0))
    (D : ∀ x, HasDerivAt (fun t => t*U t) (U x-W x) x)
    (decay : Tendsto (fun t => t*U t) atTop (𝓝 0)) :
    (∫ t in Ioi 0, d.clipped t * W t) =
      2 * (∫ t in Ioi 0, d.clipped t * U t) - ∫ t in Ioi 0, d.past t*U t := by
  rw [d.clippedSum hw,d.clippedSum hu,d.pastSum hu,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [atomParts (d.pos i) hu hw D decay]
  ring

#print axioms dilation
end BrownianSpan.Layout
