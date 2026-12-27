import CoreTailRoots

/-! Checked integer evaluations at rational arguments x/1000. -/
noncomputable section
open Real Polynomial
namespace BrownianSpan.ScaleProof

def pair (x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,2000-x)
  | n+1 =>
    let r := pair x n
    (r.2,((2*(n:ℤ)+4)*1000-x)*r.2-((n:ℤ)+1)*(n+2:ℤ)*1000000*r.1)

theorem evalPair (x : ℤ) (n : ℕ) :
    ((pair x n).1 : ℝ) = 1000^n * eval ((x:ℝ)/1000) (lagOne n) ∧
    ((pair x n).2 : ℝ) = 1000^(n+1) * eval ((x:ℝ)/1000) (lagOne (n+1)) := by
  induction n with
  | zero =>
    have hz : lagOne 0 = 1 := by simp [lagOne,lag]
    have ho : lagOne 1 = 2-X := by simp [lagOne,lag]; ring
    simp [pair,hz,ho]
    ring
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [pair, lagOneTwo]
    simp only [eval_sub,eval_mul,eval_add,eval_natCast,eval_one,eval_X,eval_ofNat,
      Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,Int.cast_ofNat,
      ih.1, ih.2, pow_succ]
    ring

theorem signNegative {x : ℤ} {n : ℕ} (hx : (pair x n).1 < 0) :
    eval ((x:ℝ)/1000) (lagOne n) < 0 := by
  have e : ((pair x n).1 : ℝ) < 0 := by exact_mod_cast hx
  rw [(evalPair _ _).1] at e
  exact neg_of_mul_neg_right e (by positivity)

theorem signPositive {s x : ℤ} {n : ℕ}
    (h : ∀ j : Fin (n+1), 0 < s^(j:ℕ) * (pair x j).1) :
    ∀ j ≤ n, 0 < signedValue (s:ℝ) ((x:ℝ)/1000) j := by
  intro j hj
  have e : (0:ℝ) < (s:ℝ)^j * ((pair x j).1 : ℝ) := by
    exact_mod_cast (h ⟨j,Nat.lt_succ_of_le hj⟩)
  rw [(evalPair _ _).1,mul_left_comm] at e
  exact pos_of_mul_pos_right e (by positivity)

theorem elevenNegative : eval (310/1000:ℝ) (lagOne 11) < 0 := by
  simpa only [Int.cast_ofNat] using signNegative (x:=310) (n:=11) (by decide)

end BrownianSpan.ScaleProof
