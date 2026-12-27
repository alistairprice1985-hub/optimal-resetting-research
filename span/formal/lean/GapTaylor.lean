import GapTail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue

/-!
The polynomial with n Taylor terms and its two global one-sided estimates.
The odd-degree minorant is placed at m/2 when normalizing the finite rule.
-/
noncomputable section
open Set Real
namespace BrownianSpan

def term (n : ℕ) (x : ℝ) : ℝ := x^n / (n.factorial:ℝ)

def cut (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, term k x

theorem cutSucc (n : ℕ) (x : ℝ) : cut (n+1) x = cut n x + term n x :=
  Finset.sum_range_succ _ n

@[simp] theorem cutZero (x : ℝ) : cut 0 x = 0 := by simp [cut]
@[simp] theorem termZero (x : ℝ) : term 0 x = 1 := by simp [term]
@[simp] theorem cutOne (x : ℝ) : cut 1 x = 1 := by simp [cutSucc]

theorem cutAtZero (n : ℕ) : cut (n+1) 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [cutSucc, ih]; simp [term]

theorem termDerivative (n : ℕ) (x : ℝ) : HasDerivAt (term (n+1)) (term n x) x := by
  unfold term
  convert (hasDerivAt_pow (n+1) x).div_const (((n+1).factorial:ℕ):ℝ) using 1
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  have p : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp

theorem cutDerivative (n : ℕ) (x : ℝ) : HasDerivAt (cut n) (cut (n-1) x) x := by
  induction n with
  | zero =>
    simpa only [cutZero,Nat.zero_sub] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    cases n with
    | zero =>
      rw [show cut (0+1) = fun _ => 1 from funext cutOne, Nat.add_sub_cancel, cutZero]
      exact hasDerivAt_const x _
    | succ n =>
      rw [show cut (n+1+1) = fun y => cut (n+1) y + term (n+1) y from funext (cutSucc _)]
      rw [Nat.add_sub_cancel, cutSucc n x]
      exact ih.add (termDerivative n x)

private theorem expCutDerivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => exp (-y) * cut (n+1) y) (- exp (-x) * term n x) x := by
  convert (hasDerivAt_id' x).neg.exp.mul (cutDerivative (n+1) x) using 1
  simp only [Pi.neg_apply,Nat.add_sub_cancel,cutSucc n x]
  ring

theorem incOn {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ y, HasDerivAt f (f' y) y)
    (hp : ∀ y ∈ Icc a b, 0 ≤ f' y) (hab : a ≤ b) : f a ≤ f b := by
  have c : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) c.continuousOn
    (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => hp y (interior_subset hy))
  exact m ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem cutMinorant (m : ℕ) (hm : 0 < m) (x : ℝ) : cut (2*m) x ≤ exp x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [show 2*(n+1) = 2*n+1+1 by omega]
  have val : exp (-(0:ℝ)) * cut (2*n+1+1) 0 = 1 := by rw [cutAtZero]; simp
  have target : exp (-x) * cut (2*n+1+1) x ≤ 1 := by
    rw [← val]
    rcases le_total x 0 with h | h
    · apply incOn (expCutDerivative (2*n+1)) _ h
      intro y hy
      apply mul_nonneg_of_nonpos_of_nonpos (by simp [(exp_pos _).le])
      unfold term
      rw [pow_succ,pow_mul]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy.2) (by positivity)
    have z := incOn (f := fun y => -(exp (-y) * cut (2*n+1+1) y))
      (fun y => (expCutDerivative (2*n+1) y).neg) (by
        intro y hy
        have p := hy.1
        dsimp [term]
        rw [neg_mul,neg_neg]
        positivity) h
    exact neg_le_neg_iff.mp z
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at target
  exact target

theorem cutOver (m : ℕ) (t : ℝ) (ht : 0 ≤ t) : 1 ≤ exp t * cut (2*m+1) (-t) := by
  have z := incOn (f:=fun y => -(exp (-y)*cut (2*m+1) y))
    (fun y => (expCutDerivative (2*m) y).neg) (by
      intro y _
      dsimp [term]
      rw [neg_mul,neg_neg,pow_mul]
      positivity) (neg_nonpos.mpr ht)
  simpa only [neg_le_neg_iff,neg_neg,neg_zero,cutAtZero,exp_zero,mul_one] using z

theorem cutResidual {m : ℕ} {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ (m:ℝ)/2) :
    1-exp t*cut (2*m) (-t) ≤ taylorSize m := by
  have h := cutOver m t ht
  rw [cutSucc, mul_add] at h
  have e : term (2*m) (-t) = t^(2*m)/((2*m).factorial:ℝ) := by
    unfold term
    rw [pow_mul,neg_sq,pow_mul]
  rw [e] at h
  unfold taylorSize
  refine le_trans (b:=exp t*(t^(2*m)/((2*m).factorial:ℝ))) (by linarith) ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (exp_le_exp.mpr hu) (pow_le_pow_left₀ ht hu _) (by positivity) (exp_pos _).le

#print axioms cutMinorant
#print axioms cutResidual
end BrownianSpan
