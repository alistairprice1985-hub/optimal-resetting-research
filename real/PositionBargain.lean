import PositionAchieve
import PositionMiddle

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

theorem mid (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (ep:0<ε) (em:ε≤1)
    (trim:1-Real.log ε≤12000*(1+Real.log (1+PositionCap.budget K b c L₁ L₂))) :
    ∃k:ℕ, 1≤k ∧ Smooth K b c L₁ L₂ (1+ε) k ∧
      (1-Real.log ε)*(1+Real.log (1+PositionCap.budget K b c L₁ L₂))≤10^15*k:=by
  let z:=1+Real.log (1+PositionCap.budget K b c L₁ L₂)
  have x:=budget_pos kp bp cp l r
  have zp:0≤z:=by
    unfold z
    linarith [Real.log_nonneg (by linarith : 1≤1+PositionCap.budget K b c L₁ L₂)]
  rcases pairPrice x ep em (by norm_num : (1:ℝ)≤12000) trim with h|⟨N,j,a,u,p,t,m⟩
  · obtain ⟨k,i,g,w⟩:=enough kp bp cp unit l r (by norm_num : (2:ℝ)≤2)
    refine ⟨k,i,g.reduce (by linarith),?_⟩
    have lp:=Real.log_pos (by norm_num : (1:ℝ)<2)
    have q:z≤210*k:=by
      have r:z≤z/Real.log 2:=by
        rw [le_div_iff₀ lp]
        exact mul_le_of_le_one_right zp (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      change 1+z/Real.log 2≤210*k at w
      linarith
    change (1-Real.log ε)*z≤10^15*k
    linarith [mul_le_mul_of_nonneg_right h zp]
  obtain ⟨k,i,g,w⟩:=stack kp bp cp unit l r ep a u p t
  exact ⟨_,i,g,by linarith [Nat.cast_nonneg (α:=ℝ) k]⟩
#print axioms mid

end RealRestart.Spacing.PositionBase
