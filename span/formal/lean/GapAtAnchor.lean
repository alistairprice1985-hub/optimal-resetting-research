import GapFunctional
import GapSlice

/-! At q=1, all test polynomials of degree below 2m annihilate the gap. -/
noncomputable section
open Real Polynomial
namespace BrownianSpan
namespace Layout

variable {m : ℕ} (a : Layout m) (ν : ℝ)

theorem defectOne (q : ℝ) :
    q*a.defect ν q 1 = ν^2 - (ν^2+q^2)*a.transform q := by
  conv_rhs => lhs; rw [← mul_one (ν^2), ←a.total]
  simp only [defect,LinearMap.coe_mk,AddHom.coe_mk,transform,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [derivative_one,eval_one,eval_zero]
  linarith only [congrArg (fun t => a.p i*ν^2*t) (segmentOne (a.pos i) q)]

theorem defectBasis (k : ℕ) :
    a.defect ν 1 (tBasis k) = -a.tilt.residual ν (k+1) 0 := by
  rw [Rule.residual,neg_zero,cutAtZero,mul_one]
  conv_rhs => arg 1; rhs; rw [← mul_one (ν^2),←a.total]
  simp only [defect,LinearMap.coe_mk,AddHom.coe_mk,tilt,Rule.test,sub_zero,
    Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [segmentBasis (a.pos i),evalBasis,diffBasis,Nat.add_sub_cancel,
    show k+1-2 = k-1 by omega,cutSucc k (a.x i)]
  ring

theorem defectZero (h : a.tilt.Matches ν (2*m)) {P : ℝ[X]}
    (deg : P.natDegree < 2*m) : a.defect ν 1 P = 0 := by
  rw [P.as_sum_range_C_mul_X_pow' deg,map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have zero : a.defect ν 1 (tBasis k) = 0 := by
    rw [defectBasis,a.tilt.residualZero h (Finset.mem_range.mp hk) 0,neg_zero]
  rw [tBasis,formC] at zero
  have hf : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [formC,(mul_eq_zero.mp zero).resolve_left (one_div_ne_zero hf),mul_zero]

#print axioms defectZero
end Layout
end BrownianSpan

