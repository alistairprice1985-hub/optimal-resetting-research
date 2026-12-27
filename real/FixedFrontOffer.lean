import FixedFront
import FixedRescaled

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed Switches.Brownian

theorem frontOffer (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (sm:min L₁ L₂≤b) :
    ∃ m:ℕ, 1≤m ∧ c^2*front K b L₁ L₂≤10^211*(m:ℝ)^4 ∧
      SmoothFixed b c K L₁ L₂ m ∧ (m=1 ∨ Menu b c K L₁ L₂ m):=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  obtain ⟨X,Y,xp,x1,xl,yr,xy,yx,t⟩:=frontScales K c bp l r sm
  let A:=K*(b*c)^2*X*Y^2/10^50
  by_cases small:A≤10^160
  · refine ⟨1,le_rfl,?_,fixedOne kp bp cp unit l r,.inl rfl⟩
    unfold A at small
    rw [t,Nat.cast_one,one_pow,mul_one]
    linarith
  obtain ⟨m,i,_,ub,lb⟩:=Harvest.choice complete (lt_of_not_ge small)
  unfold A at ub lb
  have dim:2≤2*m:=by omega
  have cash:10^120*((2*m:ℕ):ℝ)^4≤K*(b*c)^2*X*Y^2:=by
    push_cast
    linarith [show 0≤(m:ℝ)^4 by positivity]
  have w:=mul_le_of_le_one_right bp.le (show c≤1 by linarith)
  have xx:=(mul_le_mul_of_nonneg_right w xp.le).trans xl
  have yy:=(mul_le_mul_of_nonneg_right w (xp.le.trans xy)).trans yr
  have ok: RangeAt b c K L₁ L₂ m:=by
    rcases le_total L₁ L₂ with h|h
    · rw [min_eq_left h] at xl
      rw [max_eq_right h] at yy
      have f:=rescaledFrame (L₁:=L₁) (L₂:=L₂) exponential bp cp unit false xp x1 xl yy xy yx dim cash
      exact frameUse complete exponential (build ℝ) (endProduction ℝ) kp cp unit f rfl i
    rw [min_eq_right h] at xx
    rw [max_eq_left h] at yr
    have f:=rescaledFrame (L₁:=L₁) (L₂:=L₂) exponential bp cp unit true xp x1 xx yr xy yx dim cash
    exact frameUse complete exponential (build ℝ) (endProduction ℝ) kp cp unit f rfl i
  refine ⟨m,i,?_,rangeSmooth ok,.inr (menu ok)⟩
  linarith [show 0≤(m:ℝ)^4 by positivity]

#print axioms frontOffer

end Junction
end RealRestart
