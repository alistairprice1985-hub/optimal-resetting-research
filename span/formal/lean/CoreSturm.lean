import GapExtreme
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Laguerre equation in normal form and an estimate for the first root. -/
noncomputable section
open Polynomial Set Real
namespace BrownianSpan.Sturm

theorem qprime (n : ℕ) : derivative (X * lagOne n) = (n+1:ℝ[X])*lag n := by
  rw [derivative_mul, derivative_X, lagOneStep, map_sub]
  linear_combination -lag_ode n

def Q (n : ℕ) (t : ℝ) := eval t (X * lagOne n)
def R (n : ℕ) (t : ℝ) := ((n:ℝ)+1)*eval t (lag n)

theorem qd (n : ℕ) (t : ℝ) : HasDerivAt (Q n) (R n t) t := by
  have h := (X * lagOne n).hasDerivAt t
  rw [qprime,eval_mul,eval_add,eval_natCast,eval_one] at h
  exact h

theorem rd (n : ℕ) (t : ℝ) :
    HasDerivAt (R n) (((n:ℝ)+1)*eval t (derivative (lag n))) t :=
  ((lag n).hasDerivAt t).const_mul _

def Y (n : ℕ) (t : ℝ) := exp (-t/2)*Q n t
def Yp (n : ℕ) (t : ℝ) := exp (-t/2)*(R n t-Q n t/2)
def Ypp (n : ℕ) (t : ℝ) := exp (-t/2)*(Q n t/4 - ((n:ℝ)+1)*eval t (lagOne n))

theorem expd (t : ℝ) : HasDerivAt (fun u => exp (-u/2)) (exp (-t/2)*(-1/2)) t :=
  (((hasDerivAt_id' t).neg.div_const 2).exp)

theorem yd (n : ℕ) (t : ℝ) : HasDerivAt (Y n) (Yp n t) t := by
  unfold Y Yp
  convert (expd t).mul (qd n t) using 1
  ring

theorem ypd (n : ℕ) (t : ℝ) : HasDerivAt (Yp n) (Ypp n t) t := by
  unfold Yp Ypp
  convert (expd t).mul ((rd n t).sub ((qd n t).div_const 2)) using 1
  simp only [lagOneStep,eval_sub,Pi.sub_apply,R]
  ring

theorem equation (n : ℕ) (t : ℝ) :
    t * Ypp n t = (t/4-((n:ℝ)+1))*Y n t := by
  unfold Ypp Y Q
  rw [eval_mul,eval_X]
  ring

theorem yz (n : ℕ) : Y n 0 = 0 := by simp [Y,Q]

theorem yn (n : ℕ) {t : ℝ} (h : eval t (lagOne n) = 0) : Y n t = 0 := by
  simp only [Y,Q,eval_mul,h,mul_zero]

theorem yPos {n : ℕ} {t l : ℝ} (hl : IsLeast (rootSet (lagOne n)) l)
    (ht : 0 < t) (tl : t < l) : 0 < Y n t := by
  have pos : 0 < eval t (lagOne n) := by
    by_contra! k
    have h : Continuous (fun x : ℝ => eval x (lagOne n)) :=
      continuous_iff_continuousAt.mpr (fun x => ((lagOne n).hasDerivAt x).continuousAt)
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc' ht.le h.continuousOn
      (show (0:ℝ) ∈ Icc (eval t (lagOne n)) (eval 0 (lagOne n)) from
        ⟨k,(lagOneData n).2.2.le⟩)
    exact (not_le.mpr tl) ((hl.2 e).trans hx.2)
  unfold Y Q
  rw [eval_mul,eval_X]
  exact mul_pos (exp_pos _) (mul_pos ht pos)

#print axioms equation
end BrownianSpan.Sturm
