import FixedRange
import FixedEffective
import FixedEndMain
import FixedShort
import FixedLong

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed Switches.Brownian

/-- A construction of the right order for all sufficiently large
scores. The number used in the definition is deliberately coarse. -/
def Offer (b c K L₁ L₂:ℝ) :=
  need K L₁ L₂ (b*c) ≤ 10^212 ∨
    ∃ m:ℕ,1≤m ∧ need K L₁ L₂ (b*c)≤10^212*(m:ℝ)^4 ∧ RangeAt b c K L₁ L₂ m

theorem bcCap (bp:0<b) (cp:0<c) (unit:b+c=1) : b*c≤1:=by
  nlinarith [sq_nonneg (b-c)]

variable [Bridge.Euclidean ℝ]

theorem afford (make:Producer ℝ) (kp:1≤K) (cp:0<c) (unit:b+c=1)
    {rev:Bool} (f:Frame Switches.Brownian.exp rev (2*m) b c L₁ L₂ K) (i:1≤m)
    (paid:need K L₁ L₂ (b*c)≤10^212*(m:ℝ)^4) :
    Offer b c K L₁ L₂:=by
  exact Or.inr ⟨m,i,paid,frameUse complete exponential make (endProduction ℝ)
    kp cp unit f rfl i⟩

theorem shortOffer (make:Producer ℝ)
    (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (sm:min L₁ L₂≤2) : Offer b c K L₁ L₂:=by
  obtain ⟨X,Y,xp,x1,xl,yr,xy,yx,t⟩:=
    effective kp (mul_pos bp cp) (bcCap bp cp unit) l r sm
  let A:=K*(b*c)^2*X*Y^2/10^50
  by_cases small:A≤10^160
  · left;unfold A at small;linarith
  obtain ⟨m,i,_,ub,lb⟩:=Harvest.choice complete (lt_of_not_ge small)
  unfold A at ub lb
  have dim:2≤2*m:=by omega
  have paid:need K L₁ L₂ (b*c)≤10^212*(m:ℝ)^4:=by
    linarith [show 0≤(m:ℝ)^4 by positivity]
  have cash:10^120*((2*m:ℕ):ℝ)^4≤K*(b*c)^2*X*Y^2:=by
    push_cast
    linarith [show 0≤(m:ℝ)^4 by positivity]
  rcases le_total L₁ L₂ with h|h
  · rw [min_eq_left h] at xl
    rw [max_eq_right h] at yr
    exact afford make kp cp unit (shortFrame exponential bp cp unit false xp x1 xl yr xy yx dim cash) i paid
  rw [min_eq_right h] at xl
  rw [max_eq_left h] at yr
  exact afford make kp cp unit (shortFrame exponential bp cp unit true xp x1 xl yr xy yx dim cash) i paid

#print axioms shortOffer

end Junction
end RealRestart
