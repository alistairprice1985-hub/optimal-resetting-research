import CoreIntegralLaw

/-! Weighted half-line integrals and their exact finite-sum decompositions. -/
noncomputable section
open Set MeasureTheory
namespace BrownianSpan.Obstruction
variable {W : ℝ → ℝ} {b : ℝ}

theorem clipIntegrable (hb : 0 < b) (hw : IntegrableOn W (Ioi 0)) :
    IntegrableOn (fun t => min t b * W t) (Ioi 0) := by
  have h : Continuous (fun t : ℝ => min t b) := continuous_id.min continuous_const
  apply Integrable.bdd_mul hw h.aestronglyMeasurable (c:=b)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (lt_min ht hb)]
  exact min_le_right _ _

theorem stepIntegrable (b : ℝ) (hw : IntegrableOn W (Ioi 0)) :
    IntegrableOn (fun t => (if b ≤ t then b else 0) * W t) (Ioi 0) := by
  have h := (hw.const_mul b).indicator (measurableSet_Ici (a:=b))
  simpa only [Set.indicator,mem_Ici,ite_mul,zero_mul] using h

end BrownianSpan.Obstruction

namespace BrownianSpan.Layout
open BrownianSpan.Obstruction
variable {n : ℕ} (d : Layout n)

theorem clippedInt {W : ℝ → ℝ} (hw : IntegrableOn W (Ioi 0)) :
    IntegrableOn (fun t => d.clipped t * W t) (Ioi 0) := by
  simp only [clipped,Finset.sum_mul,mul_assoc]
  exact integrable_finset_sum _ (fun i _ => (clipIntegrable (d.pos i) hw).const_mul (d.p i))

theorem pastInt {W : ℝ → ℝ} (hw : IntegrableOn W (Ioi 0)) :
    IntegrableOn (fun t => d.past t * W t) (Ioi 0) := by
  simp only [past,Finset.sum_mul,mul_assoc]
  exact integrable_finset_sum _ (fun i _ => (stepIntegrable (d.x i) hw).const_mul (d.p i))

theorem clippedSum {W : ℝ → ℝ} (hw : IntegrableOn W (Ioi 0)) :
    (∫ t in Ioi 0, d.clipped t * W t) =
    ∑ i, d.p i * ∫ t in Ioi 0, min t (d.x i) * W t := by
  simp only [clipped,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _ => (clipIntegrable (d.pos i) hw).const_mul (d.p i))]
  simp only [integral_const_mul]

theorem pastSum {W : ℝ → ℝ} (hw : IntegrableOn W (Ioi 0)) :
    (∫ t in Ioi 0, d.past t * W t) =
    ∑ i, d.p i * ∫ t in Ioi 0, (if d.x i ≤ t then d.x i else 0) * W t := by
  simp only [past,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _ => (stepIntegrable (d.x i) hw).const_mul (d.p i))]
  simp only [integral_const_mul]

#print axioms clippedSum
#print axioms pastSum
end BrownianSpan.Layout
