import GapTaylor
import GapMoments

/-! A shifted polynomial identity for any finite rule with the prescribed moments. -/
noncomputable section
open Real
namespace BrownianSpan

structure Rule (ι : Type*) where
  s : Finset ι
  w : ι → ℝ
  x : ι → ℝ

namespace Rule
variable {ι : Type*} (r : Rule ι)

/-- Weights include the tilt and the factor ν². -/
def Matches (ν : ℝ) (N : ℕ) : Prop :=
  ∀ k < N, ∑ i ∈ r.s, r.w i * term k (r.x i) = moment ν k

def test (n : ℕ) (t : ℝ) := ∑ i ∈ r.s, r.w i * cut n (r.x i-t)

def residual (ν : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1+ν^2)*r.test n t - 2*r.test (n-1) t + r.test (n-2) t - ν^2*cut n (-t)

@[simp] theorem testZero (t : ℝ) : r.test 0 t = 0 := by simp [test]

theorem testDerivative (n : ℕ) (t : ℝ) :
    HasDerivAt (r.test n) (-(r.test (n-1) t)) t := by
  unfold test
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [Function.comp_def,mul_neg,mul_one]
    using (((cutDerivative n (r.x i - t)).comp t ((hasDerivAt_id' t).const_sub (r.x i))).const_mul
      (r.w i))

theorem residualDerivative (ν : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (r.residual ν n) (-r.residual ν (n-1) t) t := by
  have h := (cutDerivative n (-t)).comp t (hasDerivAt_id' t).neg
  have p := ((r.testDerivative n t).const_mul (1+ν^2)).sub
    ((r.testDerivative (n-1) t).const_mul 2)
  convert (p.add (r.testDerivative (n-2) t)).sub (h.const_mul (ν^2)) using 1
  simp only [residual,show n-1-1 = n-2 by omega,show n-2-1=n-1-2 by omega]
  ring

theorem matchZero {ν : ℝ} {N : ℕ} (rule : r.Matches ν N) {k : ℕ} (hk : k ≤ N) :
    r.test k 0 = 1 - coef ν k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hk)
    unfold test at hh ⊢
    simp only [sub_zero] at hh
    simp only [sub_zero,cutSucc,mul_add,Finset.sum_add_distrib,hh,rule k hk]
    linarith only [coefDiff ν k]

theorem residualZero {ν : ℝ} {N : ℕ} (rule : r.Matches ν N) {k : ℕ} (hk : k ≤ N)
    (t : ℝ) : r.residual ν k t = 0 := by
  induction k generalizing t with
  | zero => simp [residual]
  | succ k ih =>
    have d : ∀ x, HasDerivAt (r.residual ν (k+1)) 0 x := by
      intro x
      simpa only [Nat.add_sub_cancel,ih (Nat.le_of_succ_le hk),neg_zero] using
        r.residualDerivative ν (k+1) x
    rw [is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
        (fun x => (d x).deriv) t 0]
    rw [residual, neg_zero, cutAtZero, mul_one,
      r.matchZero rule hk, r.matchZero rule (by omega : k+1-1 ≤ N),
      r.matchZero rule (by omega : k+1-2 ≤ N)]
    exact sub_eq_zero.mpr (initialRec ν (Nat.succ_pos k))

def flow (n : ℕ) (t : ℝ) := exp t * r.test n t
def slope (n : ℕ) (t : ℝ) := exp t * (r.test n t - r.test (n-1) t)
def acceleration (n : ℕ) (t : ℝ) :=
  exp t * (r.test n t - 2*r.test (n-1) t + r.test (n-2) t)

theorem flowDerivative (n : ℕ) (t : ℝ) :
    HasDerivAt (r.flow n) (r.slope n t) t := by
  convert (hasDerivAt_exp t).mul (r.testDerivative n t) using 1
  unfold slope
  ring

theorem slopeDerivative (n : ℕ) (t : ℝ) :
    HasDerivAt (r.slope n) (r.acceleration n t) t := by
  convert (hasDerivAt_exp t).mul
    ((r.testDerivative n t).sub (r.testDerivative (n-1) t)) using 1
  simp only [acceleration,show n-1-1 = n-2 by omega,Pi.sub_apply]
  ring

theorem flowForce {ν : ℝ} {N : ℕ} (rule : r.Matches ν N) (t : ℝ) :
    r.acceleration N t + ν^2 * r.flow N t = ν^2 * exp t * cut N (-t) := by
  have he := r.residualZero rule (le_refl N) t
  unfold residual at he
  unfold acceleration flow
  linarith only [congrArg (fun z => exp t*z) he]

#print axioms flowForce
end Rule
end BrownianSpan
