import CoreTilt

/-! A polynomial lower bound for exp and its exact tilted expectation.
The quotient by the displayed squared factors has positive coefficients. -/
noncomputable section
open Real Finset
namespace ResetSpanCheck.ExpBound

set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

private theorem minorant {x : ℝ} (hx : 0 ≤ x) :
    (-1/2) + (193/40)*x + (-217/80)*x^2 + (199/180)*x^3 ≤ exp x := by
  have s := Real.sum_le_exp_of_nonneg hx 7
  norm_num [sum_range_succ,Nat.factorial] at s
  apply le_trans _ s
  apply sub_nonneg.mp
  have h : 0 ≤ (x - 1)^2 * (x - 3)^2 *
      ((1/6) + (7/360)*x + (1/720)*x^2) := by positivity
  convert h using 1
  ring

private theorem average {s : Finset ℝ} {p : ℝ → ℝ} (u : Law s p) :
    (-1/2) * moment s p 0 1 +
      (193/40) * moment s p 1 1 +
      (-217/80) * moment s p 2 1 +
      (199/180) * moment s p 3 1 ≤ 1 := by
  calc
    _ = ∑ x ∈ s, (p x * exp (-x*1)) * ((-1/2) + (193/40)*x + (-217/80)*x^2 + (199/180)*x^3) := by
      simp only [moment,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (by intro x _; ring)
    _ ≤ ∑ x ∈ s, p x := by
      apply sum_le_sum
      intro x hx
      refine le_trans (mul_le_mul_of_nonneg_left (minorant (u.positive x hx).le)
        (mul_pos (u.prob x hx) (exp_pos _)).le) ?_
      rw [mul_one,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
    _ = _ := u.total

private theorem value {w : ℝ} (lo : (3/4) ≤ w) (hi : w ≤ (4/5)) :
    1 < ((-1/2) * (1) +
      (193/40) * (2*w) +
      (-217/80) * ((-2)*w + 8*w^2) +
      (199/180) * ((-24)*w^2 + 48*w^3)) * (1-w) := by
  have h1 := sub_nonneg.mpr lo
  have h2 := sub_nonneg.mpr hi
  have h : 0 ≤ 82484 * ((4/5) - w)^4 +
      345986 * (w - (3/4))^1 * ((4/5) - w)^3 +
      (1611782/3) * (w - (3/4))^2 * ((4/5) - w)^2 +
      (1096024/3) * (w - (3/4))^3 * ((4/5) - w)^1 +
      (457648/5) * (w - (3/4))^4 := by positivity
  have d : 0 ≤ ((-1/2) * (1) +
      (193/40) * (2*w) +
      (-217/80) * ((-2)*w + 8*w^2) +
      (199/180) * ((-24)*w^2 + 48*w^3)) * (1-w) - 10001/10000 := by
    convert h using 1
    ring
  linarith only [d]

theorem test0 {s : Finset ℝ} {p : ℝ → ℝ} {l w : ℝ} {n : ℕ}
    (u : Law s p) (hl : 0 < l) (e : Van (miss l (F s p)) 1 n)
    (hw : w = 1 - F s p 1) (hk : 3 ≤ n)
    (lo : (3/4) ≤ w) (hi : w ≤ (4/5)) : False := by
  have g := average u
  rw [mu0 hl e hw (by omega),
      mu1 hl e hw (by omega),
      mu2 hl e hw (by omega),
      mu3 hl e hw (by omega),
      show F s p 1 = 1-w by linarith only [hw]] at g
  linarith only [g,value lo hi]

#print axioms test0
end ResetSpanCheck.ExpBound
