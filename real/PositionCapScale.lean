import PositionCapSides

noncomputable section
namespace RealRestart.Spacing.PositionCap
open Optical.Taper Arbor Prism.JunctionLink
variable {K L₁ L₂ b c d e x y z t u q ε E D : ℝ} {n k p : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000


theorem polyShort (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (small:min L₁ L₂≤b) :
    fixedScale K b c L₁ L₂≤10/c^2*(1+budget K b c L₁ L₂):=by
  let x:=fixedScale K b c L₁ L₂
  let q:=budget K b c L₁ L₂
  have p:0<q:=budget_pos kp bp cp l r
  have h:c^6*(x-1)^4≤q:=budget_short kp bp cp unit l r small
  have t:c^2≤1:=pow_le_one₀ cp.le (by linarith)
  have z:q≤(1+q)^4:=by
    apply le_trans (le_add_of_nonneg_left (show (0:ℝ)≤1 by norm_num))
    simpa using pow_le_pow_right₀ (show 1≤1+q by linarith) (show 1≤(4:ℕ) by decide)
  have g:c^2*(x-1)≤1+q:=by
    apply unquartic (by positivity)
    calc
      _ = c^2*(c^6*(x-1)^4):=by ring
      _ ≤ c^2*q:=mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ q:=mul_le_of_le_one_left p.le t
      _ ≤ _:=z
  change x≤10/c^2*(1+q)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem polyLong (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (big:b≤min L₁ L₂) :
    fixedScale K b c L₁ L₂≤10/(b*c)^2*(1+budget K b c L₁ L₂):=by
  let x:=fixedScale K b c L₁ L₂
  let q:=budget K b c L₁ L₂
  have p:0<q:=budget_pos kp bp cp l r
  have h:(x-1)^4≤K*(scaleLog K L₁ L₂)^2:=by
    unfold x
    rw [fixedPower kp bp cp l r]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le_one.trans kp)
  have k:=zero_lt_one.trans_le kp
  have z:(x-1)^8≤512*K^3:=calc
    _=((x-1)^4)^2:=by ring
    _≤(K*(scaleLog K L₁ L₂)^2)^2:=pow_le_pow_left₀ (by positivity) h 2
    _=K^2*(scaleLog K L₁ L₂)^4:=by ring
    _≤K^2*(512*K):=mul_le_mul_of_nonneg_left (logFourth kp l r) (sq_nonneg _)
    _=512*K^3:=by ring
  have t:b^10*c≤1:=le_trans
    (mul_le_of_le_one_right (by positivity) (by linarith)) (pow_le_one₀ bp.le (by linarith))
  have up:q^3≤(1+q)^8:=le_trans (pow_le_pow_left₀ p.le (by linarith : q≤1+q) 3)
    (pow_le_pow_right₀ (by linarith) (by decide))
  have v:((x-1)*(b*c)^2)^8≤(3*(1+q))^8:=calc
    _=(x-1)^8*(b*c)^16:=by ring
    _≤512*K^3*(b*c)^16:=mul_le_mul_of_nonneg_right z (by positivity)
    _=512*q^3*(b^10*c):=by unfold q;rw [budget_long big bp];ring
    _≤512*q^3:=mul_le_of_le_one_right (by positivity) t
    _≤_:=by linarith only [up,show 0≤q^3 by positivity]
  have g:(x-1)*(b*c)^2≤3*(1+q):=by
    by_contra! bad
    exact (not_lt_of_ge v) (pow_lt_pow_left₀ bad (by positivity) (by decide))
  have bc:b*c≤1:=le_trans (mul_le_of_le_one_right bp.le (by linarith)) (by linarith)
  change x≤10/(b*c)^2*(1+q)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [show (b*c)^2≤1 from pow_le_one₀ (mul_pos bp cp).le bc]

theorem poly (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) :
    fixedScale K b c L₁ L₂≤10/(b*c)^2*(1+budget K b c L₁ L₂):=by
  rcases le_total (min L₁ L₂) b with h|h
  · apply le_trans (polyShort kp bp cp unit l r h)
    have t:b*c≤c:=mul_le_of_le_one_left cp.le (by linarith)
    have z:=budget_pos kp bp cp l r
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_left₀ (mul_pos bp cp).le t 2)) (by positivity)
  exact polyLong kp bp cp unit l r h

theorem log_of_poly (xp:0<x) (zp:0<z) (zu:z≤1) (qp:0<q)
    (h:x≤10/z^2*(1+q)) :
    1+Real.log x≤10*(1+Real.log (1+q))/z:=by
  have a:=Real.log_le_log xp h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by norm_num)
    (by positivity),Real.log_pow] at a
  norm_num at a
  have t:=Real.log_le_sub_one_of_pos (inv_pos.mpr zp)
  rw [Real.log_inv] at t
  have j:=Real.log_nonneg (show 1≤1+q by linarith)
  have d:=Real.log_le_sub_one_of_pos (by norm_num: (0:ℝ)<10)
  rw [le_div_iff₀ zp]
  linarith [mul_le_mul_of_nonneg_right a zp.le,mul_le_mul_of_nonneg_right t zp.le,
    mul_le_mul_of_nonneg_right zu j,mul_le_mul_of_nonneg_right d zp.le,
    inv_mul_cancel₀ zp.ne']

theorem logShort (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (small:min L₁ L₂≤b) :
    1+Real.log (fixedScale K b c L₁ L₂)≤10*(1+Real.log (1+budget K b c L₁ L₂))/c:=
  log_of_poly (zero_lt_one.trans_le (lowerOne kp bp cp l.le r.le).1) cp (by linarith)
    (budget_pos kp bp cp l r) (polyShort kp bp cp unit l r small)

theorem logScale (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) :
    1+Real.log (fixedScale K b c L₁ L₂)≤10*(1+Real.log (1+budget K b c L₁ L₂))/(b*c):=
  log_of_poly (zero_lt_one.trans_le (lowerOne kp bp cp l.le r.le).1) (mul_pos bp cp)
    (le_trans (mul_le_of_le_one_right bp.le (by linarith)) (by linarith))
    (budget_pos kp bp cp l r) (poly kp bp cp unit l r)

#print axioms polyShort
#print axioms poly
#print axioms logShort
#print axioms logScale
end RealRestart.Spacing.PositionCap
