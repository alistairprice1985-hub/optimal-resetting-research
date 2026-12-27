import GapAtAnchor

/-! A product with each site as a double root kills all point terms. -/
noncomputable section
open Real Polynomial MeasureTheory Set
namespace BrownianSpan

theorem segmentSquarePos {a : ℝ} (ha : 0 < a) (q : ℝ) {P : ℝ[X]}
    (hp : eval 0 P ≠ 0) : 0 < segment a q (P^2) := by
  change 0 < ∫ t in Ioc 0 a, segmentKernel q (P^2) t
  rw [←intervalIntegral.integral_of_le ha.le]
  apply intervalIntegral.integral_pos ha (segmentContinuous _ _).continuousOn
  · intro x _
    rw [segmentKernel,eval_pow]
    exact mul_nonneg (exp_pos _).le (sq_nonneg _)
  · refine ⟨0,⟨le_rfl,ha.le⟩,?_⟩
    rw [segmentKernel,eval_pow]
    exact mul_pos (exp_pos _) (sq_pos_of_ne_zero hp)

namespace Layout
variable {m : ℕ} (a : Layout m)

def sites (s : Finset (Fin m)) : ℝ[X] := ∏ i ∈ s, (X-C (a.x i))

theorem sitesDegree (s : Finset (Fin m)) : (a.sites s).natDegree = s.card := by
  rw [sites,natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (a.x i))]
  simp

theorem sitesAtZero (s : Finset (Fin m)) : eval 0 (a.sites s) ≠ 0 := by
  rw [sites,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [eval_sub,eval_X,eval_C,zero_sub]
  exact neg_ne_zero.mpr (a.pos i).ne'

theorem sitesEval (i : Fin m) : eval (a.x i) (a.sites Finset.univ) = 0 := by
  rw [sites,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem fullPositive (hm : 0 < m) {ν : ℝ} (hν : 0 < ν) (q : ℝ) :
    0 < a.defect ν q ((a.sites Finset.univ)^2) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  simp only [defect,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  have e : eval (a.x i) (derivative (a.sites Finset.univ ^ 2)) = 0 := by
    rw [sq,derivative_mul,eval_add,eval_mul,eval_mul,a.sitesEval]
    ring
  rw [e,eval_pow,a.sitesEval]
  simp only [ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero]
  exact mul_pos (a.prob i) (mul_pos (sq_pos_of_pos hν)
    (segmentSquarePos (a.pos i) q (a.sitesAtZero _)))

theorem pairInsert {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s) :
    (C (a.x i)-X)*((C (a.x i)-X)*(a.sites s)^2) = (a.sites (insert i s))^2 := by
  rw [sites,sites,Finset.prod_insert hi]
  ring

#print axioms fullPositive
end Layout
end BrownianSpan

