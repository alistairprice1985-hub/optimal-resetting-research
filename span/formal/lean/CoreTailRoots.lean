import GapExtreme

/-!
Sign tests for the parameter-one Laguerre family. Positive signs for
all initial degrees propagate to a half-line by a cross-product recurrence.
The parameter s = ±1 controls the direction.
-/
noncomputable section
open Polynomial Real Set
namespace BrownianSpan.ScaleProof

def signedValue (s x : ℝ) (j : ℕ) := s^j * eval x (lagOne j)

private theorem step (s x : ℝ) (hs : s^2 = 1) (n : ℕ) :
    signedValue s x (n+2) =
      s*(2*(n:ℝ)+4-x)*signedValue s x (n+1) -
      ((n:ℝ)+1)*((n:ℝ)+2)*signedValue s x n := by
  unfold signedValue
  rw [lagOneTwo]
  simp only [eval_sub,eval_mul,eval_add,eval_natCast,eval_one,eval_X,eval_ofNat]
  rw [pow_add s n 2, pow_succ]
  linear_combination -(s^n * ((n:ℝ)+1)*((n:ℝ)+2)*eval x (lagOne n)) * hs

private theorem cross {s x y : ℝ} (hs : s^2=1) (h : s*(y-x) ≤ 0)
    (n : ℕ) (pos : ∀ j ≤ n, 0 < signedValue s x j) :
    0 < signedValue s y n ∧
    signedValue s x (n+1)*signedValue s y n ≤
      signedValue s y (n+1)*signedValue s x n := by
  induction n with
  | zero =>
    have hz : lagOne 0 = 1 := by simp [lagOne,lag]
    have ho : lagOne 1 = 2-X := by simp [lagOne,lag]; ring
    simp [signedValue,hz,ho]
    linarith only [h]
  | succ n ih =>
    obtain ⟨p,r⟩ := ih (fun j hj => pos j (Nat.le_succ_of_le hj))
    have px := pos (n+1) le_rfl
    have py := pos_of_mul_pos_left ((mul_pos px p).trans_le r)
      (pos n (Nat.le_succ n)).le
    refine ⟨py,?_⟩
    rw [step s x hs,step s y hs]
    have ha := mul_le_mul_of_nonneg_right h (mul_pos px py).le
    have hb := mul_le_mul_of_nonneg_left r
      (show (0:ℝ) ≤ ((n:ℝ)+1)*((n:ℝ)+2) by positivity)
    linarith only [ha,hb]

theorem noZero {s x y : ℝ} {n : ℕ} (hs : s^2=1)
    (pos : ∀ j ≤ n, 0 < signedValue s x j)
    (root : eval y (lagOne n) = 0) : 0 < s*(y-x) := by
  by_contra! h
  have p := (cross hs h n pos).1
  simp [signedValue,root] at p

/-- A negative value at degree n gives a positive zero at or before x
at every degree at least n, with no numerical root approximations. -/
theorem smallZero {x : ℝ} {m n : ℕ} (hx : 0 ≤ x)
    (neg : eval x (lagOne n) < 0) (nm : n ≤ m) :
    ∃ t, 0 < t ∧ t ≤ x ∧ eval t (lagOne m) = 0 := by
  induction m, nm using Nat.le_induction with
  | base =>
    have z := (lagOneData n).2.2
    have h : Continuous (fun t : ℝ => eval t (lagOne n)) :=
      continuous_iff_continuousAt.mpr (fun t => ((lagOne n).hasDerivAt t).continuousAt)
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hx h.continuousOn
      (show (0:ℝ) ∈ Icc (eval x (lagOne n)) (eval 0 (lagOne n)) from ⟨neg.le,z.le⟩)
    change eval t (lagOne n) = 0 at ht'
    refine ⟨t,lt_of_le_of_ne ht.1 ?_,ht.2,ht'⟩
    intro he
    rw [←he] at ht'
    exact z.ne' ht'
  | succ k _ ih =>
    obtain ⟨t,ht,le,hv⟩ := ih
    obtain ⟨u,hu,hu'⟩ := interRoot _ (k+1) (Or.inl rfl) hv (le_refl (0:ℝ)) ht
    exact ⟨u,hu.1,hu.2.le.trans le,by rw [lagOneNext]; exact hu'⟩

end BrownianSpan.ScaleProof
