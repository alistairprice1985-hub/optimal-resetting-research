import ZIdentify
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
open scoped ContDiff
open Finset Real
namespace ResetSpanCheck

variable {s t : Finset ℝ} {p h : ℝ → ℝ} {q M r : ℝ}

def moment (s : Finset ℝ) (p : ℝ → ℝ) (k : ℕ) (q : ℝ) :=
  ∑ x ∈ s, p x * exp (-x*q) * x^k

@[simp] theorem moment_zero (s : Finset ℝ) (p : ℝ → ℝ) :
    moment s p 0 = F s p := by
  funext x
  simp [F,moment,lap]

theorem momentDeriv (s : Finset ℝ) (p : ℝ → ℝ) (k : ℕ) (q : ℝ) :
    HasDerivAt (moment s p k) (-moment s p (k+1) q) q := by
  unfold moment
  rw [← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro x _
  convert ((((hasDerivAt_id' q).const_mul (-x)).exp).const_mul (p x)).mul_const (x^k) using 1
  ring

theorem FDeriv (s : Finset ℝ) (p : ℝ → ℝ) (q : ℝ) :
    HasDerivAt (F s p) (-moment s p 1 q) q := by simpa using momentDeriv s p 0 q

theorem miss_first (s : Finset ℝ) (p : ℝ → ℝ) (l : ℝ) :
    deriv (miss l (F s p)) =
       fun x => 2*x*F s p x - (l+x^2)*moment s p 1 x := by
  funext x
  have d := (((((hasDerivAt_id' x).pow 2).const_add l).mul (FDeriv s p x)).sub_const l)
  rw [show deriv (miss l (F s p)) x = _ from d.deriv]
  simp only [Pi.pow_apply]
  ring

theorem miss_second (s : Finset ℝ) (p : ℝ → ℝ) (l : ℝ) :
    deriv (deriv (miss l (F s p))) =
       fun x => 2*F s p x - 4*x*moment s p 1 x + (l+x^2)*moment s p 2 x := by
  rw [miss_first]
  funext x
  have dx := hasDerivAt_id' x
  have d := ((dx.const_mul 2).mul (FDeriv s p x)).sub
      (((dx.pow 2).const_add l).mul (momentDeriv s p 1 x))
  convert d.deriv using 1
  simp only [Pi.pow_apply]
  ring

theorem miss_third (s : Finset ℝ) (p : ℝ → ℝ) (l : ℝ) :
    deriv (deriv (deriv (miss l (F s p)))) =
       fun x => -(6*moment s p 1 x) + 6*x*moment s p 2 x - (l+x^2)*moment s p 3 x := by
  rw [miss_second]
  funext x
  have dx := hasDerivAt_id' x
  have d := (((FDeriv s p x).const_mul 2).sub
    ((dx.const_mul 4).mul (momentDeriv s p 1 x))).add
      (((dx.pow 2).const_add l).mul (momentDeriv s p 2 x))
  convert d.deriv using 1
  simp only [Pi.pow_apply]
  ring

theorem Law.positiveF (u : Law s p) (x : ℝ) : 0 < F s p x :=
  sum_pos (fun i hi => mul_pos (u.prob i hi) (exp_pos _)) u.ne

theorem Law.positiveMoment (u : Law s p) (x : ℝ) (k : ℕ) : 0 < moment s p k x :=
  sum_pos (fun i hi => mul_pos (mul_pos (u.prob i hi) (exp_pos _))
      (pow_pos (u.positive i hi) _)) u.ne

theorem Van.first {k : ℕ} (e : Van h q k) (hk : 1 ≤ k) : deriv h q = 0 := by
  simpa [iteratedDeriv_succ] using e 1 hk

theorem cubicExp (h : 0 ≤ M) : 1+M+M^2/2+M^3/6 ≤ exp M := by
  have a := Real.sum_le_exp_of_nonneg h 4
  norm_num [sum_range_succ,Nat.factorial] at a
  linarith

end ResetSpanCheck
