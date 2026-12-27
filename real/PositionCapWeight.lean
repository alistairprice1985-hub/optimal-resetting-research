import PositionCapScale
import FixedFrontOffer

noncomputable section
namespace RealRestart.Spacing.PositionCap
open Optical.Taper Arbor Prism.JunctionLink
variable {K L₁ L₂ b c d e x y z t u q ε E D : ℝ} {n k p : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000


open Junction Optical.Taper.Fixed Switches.Brownian
variable {m : ℕ} {w₀ H X Y : ℝ}

/-- When the shorter length reaches only the first path piece, no
    loss in b is needed, even for very small b. -/
def limitingWeight (b c L₁ L₂:ℝ) :=
  if min L₁ L₂≤b then c else b*c

theorem weight (bp:0<b) (cp:0<c) (unit:b+c=1) (L₁ L₂:ℝ) :
    0<limitingWeight b c L₁ L₂ ∧ limitingWeight b c L₁ L₂≤c ∧ c≤1:=by
  unfold limitingWeight
  split
  · exact ⟨cp,le_rfl,by linarith⟩
  exact ⟨mul_pos bp cp,mul_le_of_le_one_left cp.le (by linarith),by linarith⟩

theorem weight_poly (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) :
    fixedScale K b c L₁ L₂≤10/(limitingWeight b c L₁ L₂)^2*(1+budget K b c L₁ L₂):=by
  unfold limitingWeight
  split
  · exact polyShort kp bp cp unit l r (by assumption)
  exact poly kp bp cp unit l r

/-- The fourth-power budget before the additional c^3 loss. -/
def allowance (K b c L₁ L₂:ℝ):=
  K*(b*c)^2*shortSide b L₁ L₂*(longSide b L₁ L₂)^2

theorem allowance_eq (K b c L₁ L₂:ℝ) :
    c^3*allowance K b c L₁ L₂=budget K b c L₁ L₂:=by
  unfold allowance budget
  ring

theorem allowance_pos (kp:1≤K) (bp:0<b) (cp:0<c) (l:0<L₁) (r:0<L₂) :
    0<allowance K b c L₁ L₂:=by
  have t:=shortSide_pos bp l r
  have j:=longSide_pos bp l r
  have i:=zero_lt_one.trans_le kp
  unfold allowance
  positivity

theorem allowance_long (bp:0<b) (cp:0<c) (big:b≤min L₁ L₂) :
    allowance K b c L₁ L₂=K*(b*c)^2:=by
  apply mul_left_cancel₀ (show c^3≠0 by positivity)
  rw [allowance_eq,budget_long big bp]
  ring

theorem allowance_bound (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (sm:min L₁ L₂≤2) :
    (limitingWeight b c L₁ L₂)^12*(fixedScale K b c L₁ L₂-1)^4≤
      4*allowance K b c L₁ L₂:=by
  have t:=allowance_pos kp bp cp l r
  unfold limitingWeight
  by_cases h:min L₁ L₂≤b
  · rw [if_pos h]
    have cu:c≤1:=by linarith
    calc
      _≤c^6*(fixedScale K b c L₁ L₂-1)^4:=mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one cp.le cu (by decide)) (by positivity)
      _≤budget K b c L₁ L₂:=budget_short kp bp cp unit l r h
      _=c^3*allowance K b c L₁ L₂:=(allowance_eq _ _ _ _ _).symm
      _≤_:=mul_le_mul_of_nonneg_right (le_trans (pow_le_one₀ cp.le cu) (by norm_num)) t.le
  rw [if_neg h,allowance_long bp cp (le_of_not_ge h),fixedPower kp bp cp l r]
  have q:=(useLog (L₁:=L₁) (L₂:=L₂) kp (mul_pos bp cp) (bcCap bp cp unit))
  have y:=logMin kp l r
  have z:=pow_le_pow_left₀ y.1 (y.2.trans sm) 2
  have i:=zero_lt_one.trans_le kp
  apply le_trans q
  linarith only [mul_le_mul_of_nonneg_left z (show 0≤K*(b*c)^2 by positivity)]

theorem allowance_use (bp:0<b) (cp:0<c) (unit:b+c=1)
    (h:(n:ℝ)≤allowance K b c L₁ L₂) :
    (limitingWeight b c L₁ L₂)^5*(n:ℝ)≤budget K b c L₁ L₂:=by
  obtain ⟨p,s,v⟩:=weight bp cp unit L₁ L₂
  rw [←allowance_eq]
  exact mul_le_mul ((pow_le_pow_left₀ p.le s 5).trans
    (pow_le_pow_of_le_one cp.le v (by decide))) h (by positivity) (by positivity)

theorem sides (bp:0<b) (l:0<L₁) (r:0<L₂) :
    let X:=shortSide b L₁ L₂
    let Y:=longSide b L₁ L₂
    0<X ∧ X≤1 ∧ b*X≤min L₁ L₂ ∧ b*Y≤max L₁ L₂ ∧ X≤Y ∧ Y^2≤X:=by
  let X:=shortSide b L₁ L₂
  have xp:0<X:=shortSide_pos bp l r
  have xs:X≤1:=min_le_left _ _
  have xb:X≤min L₁ L₂/b:=min_le_right _ _
  have xy:X≤max L₁ L₂/b:=le_trans xb (div_le_div_of_nonneg_right
    ((min_le_left L₁ L₂).trans (le_max_left _ _)) bp.le)
  have sq:=Real.sq_sqrt xp.le
  have root:X≤Real.sqrt X:=by nlinarith [Real.sqrt_nonneg X]
  have t:longSide b L₁ L₂≤Real.sqrt X:=min_le_left _ _
  refine ⟨xp,xs,?_,?_,le_min root xy,
    (pow_le_pow_left₀ (longSide_pos bp l r).le t 2).trans_eq sq⟩
  · rw [mul_comm];exact (le_div_iff₀ bp).mp xb
  rw [mul_comm];exact (le_div_iff₀ bp).mp (min_le_right _ _)

#print axioms allowance_bound
#print axioms sides
end RealRestart.Spacing.PositionCap
