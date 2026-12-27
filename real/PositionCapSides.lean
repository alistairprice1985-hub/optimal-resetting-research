import PositionCapShapes
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace RealRestart.Spacing.PositionCap
open Optical.Taper Arbor Prism.JunctionLink
variable {K L₁ L₂ b c d e x y z t u q ε E D : ℝ} {n k p : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000


/-- Dimensionless smaller cap, truncated at the position. -/
def shortSide (b L₁ L₂:ℝ) := min 1 (min L₁ L₂/b)

/-- Dimensionless larger cap with the square-root cutoff. -/
def longSide (b L₁ L₂:ℝ) := min (Real.sqrt (shortSide b L₁ L₂)) (max L₁ L₂/b)

/-- Contrast available for a construction at prescribed position. -/
def budget (K b c L₁ L₂:ℝ) :=
  K*b^2*c^5*shortSide b L₁ L₂*(longSide b L₁ L₂)^2

theorem shortSide_pos (bp:0<b) (l:0<L₁) (r:0<L₂) :
    0<shortSide b L₁ L₂:=lt_min zero_lt_one (div_pos (lt_min l r) bp)

theorem longSide_pos (bp:0<b) (l:0<L₁) (r:0<L₂) :
    0<longSide b L₁ L₂:=lt_min (Real.sqrt_pos.2 (shortSide_pos bp l r))
      (div_pos (l.trans_le (le_max_left _ _)) bp)

theorem budget_pos (kp:1≤K) (bp:0<b) (cp:0<c) (l:0<L₁) (r:0<L₂) :
    0<budget K b c L₁ L₂:=by
  have p:=shortSide_pos bp l r
  have t:=longSide_pos bp l r
  have i:=zero_lt_one.trans_le kp
  unfold budget
  positivity

theorem joint_eq (L₁ L₂:ℝ) :
    joint L₁ L₂=min L₁ L₂*(max L₁ L₂)^2:=by
  unfold joint
  rcases le_total L₁ L₂ with h|h
  · rw [min_eq_left h,max_eq_right h];ring
  rw [min_eq_right h,max_eq_left h];ring

theorem budget_long (big:b≤min L₁ L₂) (bp:0<b) :
    budget K b c L₁ L₂ = K*b^2*c^5:=by
  have i:shortSide b L₁ L₂=1:=min_eq_left ((one_le_div bp).mpr big)
  have j:longSide b L₁ L₂=1:=by
    rw [longSide,i,Real.sqrt_one]
    exact min_eq_left ((one_le_div bp).mpr
      (big.trans ((min_le_left _ _).trans (le_max_left _ _))))
  rw [budget,i,j];ring

theorem fixedPower (kp:1≤K) (bp:0<b) (cp:0<c) (l:0<L₁) (r:0<L₂) :
    (fixedScale K b c L₁ L₂-1)^4 =
      K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c)):=by
  have j:0≤joint L₁ L₂:=by rw [joint_eq];exact mul_nonneg (lt_min l r).le (sq_nonneg _)
  have i:=zero_le_one.trans kp
  have h:0≤K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c)):=
    mul_nonneg i (le_min (sq_nonneg _) (div_nonneg j (mul_pos bp cp).le))
  rw [fixedScale,add_sub_cancel_left,←Real.rpow_mul_natCast h,
    show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one]

theorem logMin (kp:1≤K) (l:0<L₁) (r:0<L₂) :
    0≤scaleLog K L₁ L₂ ∧ scaleLog K L₁ L₂≤min L₁ L₂:=by
  have a:0<min K (min L₁ L₂):=lt_min (zero_lt_one.trans_le kp) (lt_min l r)
  exact ⟨Real.log_nonneg (by linarith),le_trans
    (Real.log_le_sub_one_of_pos (by linarith : 0<1+min K (min L₁ L₂)))
    (by linarith [min_le_right K (min L₁ L₂)])⟩

/-- In the short-arm regime the fourth power of the excess over one
    already fits the budget after scaling by c^6. -/
theorem budget_short (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (small:min L₁ L₂≤b) :
    c^6*(fixedScale K b c L₁ L₂-1)^4≤budget K b c L₁ L₂:=by
  have k:=zero_lt_one.trans_le kp
  have i:shortSide b L₁ L₂=min L₁ L₂/b:=min_eq_right ((div_le_one bp).mpr small)
  have y:=div_pos (lt_min l r) bp
  rw [fixedPower kp bp cp l r,budget,longSide,i]
  rcases le_total (Real.sqrt (min L₁ L₂/b)) (max L₁ L₂/b) with h|h
  · rw [min_eq_left h,Real.sq_sqrt y.le]
    have z:=logMin kp l r
    have t:=pow_le_pow_left₀ z.1 z.2 2
    calc
      _ ≤ c^6*(K*(min L₁ L₂)^2):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans t) k.le) (by positivity)
      _ = c*(K*c^5*(min L₁ L₂)^2):=by ring
      _ ≤ K*c^5*(min L₁ L₂)^2:=mul_le_of_le_one_left (by positivity) (by linarith)
      _ = _:=by field_simp
  rw [min_eq_right h]
  calc
    _ ≤ c^6*(K*(joint L₁ L₂/(b*c))):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) k.le) (by positivity)
    _ = _:=by rw [joint_eq];field_simp

theorem logFourth (kp:1≤K) (l:0<L₁) (r:0<L₂) :
    (scaleLog K L₁ L₂)^4≤512*K:=by
  have p:0<1+min K (min L₁ L₂):=by linarith [lt_min (zero_lt_one.trans_le kp) (lt_min l r)]
  let y:=scaleLog K L₁ L₂/4
  have y₀:0≤y:=div_nonneg (logMin kp l r).1 (by norm_num)
  have t:=pow_le_pow_left₀ y₀ (show y≤Real.exp y by linarith [Real.add_one_le_exp y]) 4
  rw [←Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*y=scaleLog K L₁ L₂ by
    unfold y;norm_num;ring] at t
  unfold y scaleLog at t
  rw [Real.exp_log p] at t
  unfold scaleLog
  linarith [min_le_left K (min L₁ L₂)]

#print axioms budget_short
#print axioms logFourth
end RealRestart.Spacing.PositionCap
