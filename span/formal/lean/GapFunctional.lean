import GapSegment

/-!
The transformed time gap as a linear functional on polynomials. Multiplication
of a test polynomial by a−X represents the differential operator D+a.
-/
noncomputable section
open Real Polynomial
namespace BrownianSpan
namespace Layout
variable {m : ℕ} (a : Layout m) (ν q : ℝ)

def defect : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∑ i, a.p i * (ν^2 * segment (a.x i) q P -
    exp (-q*a.x i)*(q*eval (a.x i) P - eval (a.x i) (derivative P)))
  map_add' P Q := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_add, eval_add]
    ring
  map_smul' c P := by
    rw [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    simp only [smul_eq_mul,smul_eq_C_mul,eval_C_mul]
    ring

theorem defectDiff (P : ℝ[X]) :
    HasDerivAt (fun z => a.defect ν z P) (-a.defect ν q (X*P)) q := by
  simp only [defect,LinearMap.coe_mk,AddHom.coe_mk,←Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((hasDerivAt_id' q).neg.mul_const (a.x i)).exp
  have j := ((hasDerivAt_id' q).mul_const (eval (a.x i) P)).sub_const
    (eval (a.x i) (derivative P))
  convert (((segmentDiff (a.x i) q P).const_mul (ν^2)).sub (h.mul j)).const_mul (a.p i)
    using 1
  simp only [Pi.neg_apply,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X]
  ring

theorem shiftedDiff (P : ℝ[X]) (r : ℝ) :
    HasDerivAt (fun z => exp (r*z)*a.defect ν z P)
      (exp (r*q)*a.defect ν q ((C r-X)*P)) q := by
  convert ((hasDerivAt_id' q).const_mul r).exp.mul (a.defectDiff ν q P) using 1
  rw [sub_mul,map_sub,formC]
  ring

#print axioms shiftedDiff
end Layout
end BrownianSpan

