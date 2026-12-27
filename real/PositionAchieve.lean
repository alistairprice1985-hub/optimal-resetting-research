import PositionQuanta
import PositionRoomPlan
import PositionWitness
import PositionCapWeight

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

theorem enough (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (qt:2≤q) :
    ∃k:ℕ, 1≤k ∧ Smooth K b c L₁ L₂ q k ∧
      1+(1+Real.log (1+PositionCap.budget K b c L₁ L₂))/Real.log q≤210*k:=by
  obtain ⟨k,i,h,z⟩:=ladder qt (budget_pos kp bp cp l r)
  refine ⟨k,i,?_,h⟩
  rcases z with rfl|z
  · exact one kp bp cp unit l r q
  have tp:2≤(4096000*q)^(2*k):=by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1≤4096000*q)
      (show 1≤2*k by omega))
    rw [pow_one]
    linarith
  obtain ⟨T,a₁,a₂,g,_,price⟩:=floors kp bp cp unit l r tp z
  obtain ⟨_,_,_,u⟩:=g.plan bp cp unit (tp.trans price)
  exact realizePlan u qt i price

theorem slope (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) :
    limitingWeight b c L₁ L₂*(1+Real.log (fixedScale K b c L₁ L₂))≤
      10*(1+Real.log (1+PositionCap.budget K b c L₁ L₂)):=by
  rw [mul_comm]
  unfold limitingWeight
  split
  · exact (le_div_iff₀ cp).mp (logShort kp bp cp unit l r (by assumption))
  exact (le_div_iff₀ (mul_pos bp cp)).mp (logScale kp bp cp unit l r)

theorem large (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (qt:2≤q) :
    ∃k:ℕ, 1≤k ∧ Smooth K b c L₁ L₂ q k ∧
      limitingWeight b c L₁ L₂*(1+Real.log (fixedScale K b c L₁ L₂)/Real.log q)≤2100*k:=by
  obtain ⟨k,i,h,z⟩:=enough kp bp cp unit l r qt
  obtain ⟨p,a,f⟩:=weight bp cp unit L₁ L₂
  have lp:=Real.log_pos (show 1<q by linarith)
  have x:=slope kp bp cp unit l r
  refine ⟨k,i,h,?_⟩
  rw [mul_add,mul_one,←mul_div_assoc,add_comm,←le_sub_iff_add_le,div_le_iff₀ lp]
  rw [add_comm 1,←le_sub_iff_add_le,div_le_iff₀ lp] at z
  linarith [mul_le_of_le_one_left lp.le (a.trans f)]

#print axioms large

end RealRestart.Spacing.PositionBase
