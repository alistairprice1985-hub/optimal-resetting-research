import GapSegment

/-! Finite Laplace integrals for the factorial monomial basis. -/
noncomputable section
open Real Polynomial MeasureTheory Set
namespace BrownianSpan

def tBasis (k : ℕ) : ℝ[X] := C (1/(k.factorial:ℝ)) * X^k

@[simp] theorem evalBasis (k : ℕ) (x : ℝ) : eval x (tBasis k) = term k x := by
  simp only [tBasis,eval_mul,eval_C,eval_pow,eval_X,term]
  ring

theorem diffBasis (k : ℕ) (x : ℝ) :
    eval x (derivative (tBasis k)) = cut k x - cut (k-1) x := by
  cases k with
  | zero => simp [tBasis]
  | succ k =>
    rw [Nat.add_sub_cancel,cutSucc k x, add_sub_cancel_left]
    have h := (tBasis (k+1)).hasDerivAt x
    simp only [evalBasis] at h
    exact h.unique (termDerivative k x)

theorem segmentBasis {a : ℝ} (ha : 0 < a) (k : ℕ) :
    segment a 1 (tBasis k) = 1 - exp (-a) * cut (k+1) a := by
  let G := fun t => -(exp (-t) * cut (k+1) t)
  have hd (t : ℝ) : HasDerivAt G (segmentKernel 1 (tBasis k) t) t := by
    convert ((hasDerivAt_id' t).neg.exp.mul (cutDerivative (k+1) t)).neg using 1
    simp only [segmentKernel,neg_one_mul,evalBasis,Pi.neg_apply,Nat.add_sub_cancel,cutSucc k t]
    ring
  change (∫ t in Ioc 0 a, segmentKernel 1 (tBasis k) t) = _
  rw [←intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((segmentContinuous _ _).intervalIntegrable _ _)]
  simp only [G,cutAtZero,neg_zero,exp_zero]
  ring

theorem segmentOne {a : ℝ} (ha : 0 < a) (q : ℝ) :
    q * segment a q 1 = 1 - exp (-q*a) := by
  let G := fun t => -exp (-q*t)
  have hd (t : ℝ) : HasDerivAt G (q * segmentKernel q 1 t) t := by
    convert ((hasDerivAt_id' t).const_mul (-q)).exp.neg using 1
    simp only [segmentKernel,eval_one,Pi.neg_apply]
    ring
  change q * (∫ t in Ioc 0 a, segmentKernel q 1 t) = _
  rw [←integral_const_mul,←intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_const.mul (segmentContinuous _ _)).intervalIntegrable _ _)]
  simp only [G,mul_zero,exp_zero]
  ring

#print axioms segmentBasis
#print axioms segmentOne
end BrownianSpan

