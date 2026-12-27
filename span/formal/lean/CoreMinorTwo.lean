import CoreTilt

/-! A polynomial lower bound for exp and its exact tilted expectation.
The quotient by the displayed squared factors has positive coefficients. -/
noncomputable section
open Real Finset
namespace ResetSpanCheck.ExpBound

set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

private theorem minorant {x : ℝ} (hx : 0 ≤ x) :
    (-3710018005401931733/308880000000000000) + (699616813987811026693/25945920000000000000)*x + (-30682163418806889749/1945944000000000000)*x^2 + (68214056191341859973/20756736000000000000)*x^3 ≤ exp x := by
  have s := Real.sum_le_exp_of_nonneg hx 14
  norm_num [sum_range_succ,Nat.factorial] at s
  apply le_trans _ s
  apply sub_nonneg.mp
  have h : 0 ≤ (x - (6/5))^2 * (x - (43/10))^2 *
      ((2173552193294717/4447872000000000) + (8291371410144181/124540416000000000)*x + (1911176444249/230630400000000)*x^2 + (5866269237091/6227020800000000)*x^3 + (609424073/6227020800000)*x^4 + (192676831/20756736000000)*x^5 + (497281/622702080000)*x^6 + (37943/622702080000)*x^7 + (1/259459200)*x^8 + (1/6227020800)*x^9) := by positivity
  convert h using 1
  ring

private theorem average {s : Finset ℝ} {p : ℝ → ℝ} (u : Law s p) :
    (-3710018005401931733/308880000000000000) * moment s p 0 1 +
      (699616813987811026693/25945920000000000000) * moment s p 1 1 +
      (-30682163418806889749/1945944000000000000) * moment s p 2 1 +
      (68214056191341859973/20756736000000000000) * moment s p 3 1 ≤ 1 := by
  calc
    _ = ∑ x ∈ s, (p x * exp (-x*1)) * ((-3710018005401931733/308880000000000000) + (699616813987811026693/25945920000000000000)*x + (-30682163418806889749/1945944000000000000)*x^2 + (68214056191341859973/20756736000000000000)*x^3) := by
      simp only [moment,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (by intro x _; ring)
    _ ≤ ∑ x ∈ s, p x := by
      apply sum_le_sum
      intro x hx
      refine le_trans (mul_le_mul_of_nonneg_left (minorant (u.positive x hx).le)
        (mul_pos (u.prob x hx) (exp_pos _)).le) ?_
      rw [mul_one,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
    _ = _ := u.total

private theorem value {w : ℝ} (lo : (4/5) ≤ w) (hi : w ≤ (40000/42209)) :
    1 < ((-3710018005401931733/308880000000000000) * (1) +
      (699616813987811026693/25945920000000000000) * (2*w) +
      (-30682163418806889749/1945944000000000000) * ((-2)*w + 8*w^2) +
      (68214056191341859973/20756736000000000000) * ((-24)*w^2 + 48*w^3)) * (1-w) := by
  have h1 := sub_nonneg.mpr lo
  have h2 := sub_nonneg.mpr hi
  have h : 0 ≤ (1417187354353817190236463239929122595243/3670904754669112733380608000000000000) * ((40000/42209) - w)^4 +
      (1267479551284067911747566937643994917437/367090475466911273338060800000000000) * (w - (4/5))^1 * ((40000/42209) - w)^3 +
      (420186388740149386149283689799184413519/61181745911151878889676800000000000) * (w - (4/5))^2 * ((40000/42209) - w)^2 +
      (290718835364710556731073222933630474927/73418095093382254667612160000000000) * (w - (4/5))^3 * ((40000/42209) - w)^1 +
      (26393076618507941147729347805305781/29367238037352901867044864000000000) * (w - (4/5))^4 := by positivity
  have d : 0 ≤ ((-3710018005401931733/308880000000000000) * (1) +
      (699616813987811026693/25945920000000000000) * (2*w) +
      (-30682163418806889749/1945944000000000000) * ((-2)*w + 8*w^2) +
      (68214056191341859973/20756736000000000000) * ((-24)*w^2 + 48*w^3)) * (1-w) - 10001/10000 := by
    convert h using 1
    ring
  linarith only [d]

theorem test1 {s : Finset ℝ} {p : ℝ → ℝ} {l w : ℝ} {n : ℕ}
    (u : Law s p) (hl : 0 < l) (e : Van (miss l (F s p)) 1 n)
    (hw : w = 1 - F s p 1) (hk : 3 ≤ n)
    (lo : (4/5) ≤ w) (hi : w ≤ (40000/42209)) : False := by
  have g := average u
  rw [mu0 hl e hw (by omega),
      mu1 hl e hw (by omega),
      mu2 hl e hw (by omega),
      mu3 hl e hw (by omega),
      show F s p 1 = 1-w by linarith only [hw]] at g
  linarith only [g,value lo hi]

#print axioms test1
end ResetSpanCheck.ExpBound
