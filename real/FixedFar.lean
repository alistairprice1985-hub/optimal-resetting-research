import FixedOffer

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed Switches.Brownian

/-- A bracket for the reduced contrast fits in both actual arms. -/
theorem longLog (kp:1≤K) (l:2≤L₁) (r:2≤L₂)
    (p:0<z) (s:z≤1) (big:1≤K*z^4) :
    1≤K*z^2 ∧ ∃ k:ℕ,(2:ℝ)^k≤K*z^2 ∧ (2:ℝ)^k≤L₁ ∧ (2:ℝ)^k≤L₂ ∧
      need K L₁ L₂ z ≤64*(K*z^2*(1/2)^2*(1+(k:ℝ))^2):=by
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  obtain ⟨i,j,w⟩:=reduceLog kp (by linarith:L₁>0) (by linarith:L₂>0) p big
  obtain ⟨k,low,hi⟩:=bracketBelow complete (le_min i (le_min (show 1≤L₁ by linarith)
    (show 1≤L₂ by linarith)))
  obtain ⟨a,aux⟩:=le_min_iff.mp low
  obtain ⟨b,c⟩:=le_min_iff.mp aux
  refine ⟨i,k,a,b,c,?_⟩
  have t:scaleLog K L₁ L₂≤4*(1+(k:ℝ)):=by
    have u:= (logBrackets low hi).2
    unfold scaleLog at *
    linarith
  apply (useLog kp p s).trans
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j t 2) (show 0≤K*z^2 by linarith)]

variable [Bridge.Euclidean ℝ]

theorem longOffer (make:Producer ℝ)
    (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:2≤L₁) (r:2≤L₂) :
    Offer b c K L₁ L₂:=by
  rcases le_total (K*(b*c)^4) 1 with small|big
  · left
    exact (smallNeed kp (mul_pos bp cp) (by linarith) (by linarith) small).trans (by norm_num)
  obtain ⟨i,k,a,u,v,w⟩:=longLog kp l r (mul_pos bp cp) (bcCap bp cp unit) big
  rcases harvest complete exponential k (by norm_num:(0:ℝ)<1/2) (by norm_num)
      i l r (Or.inr ⟨by norm_num,a,u,v⟩) with small|⟨m,H,j,low,hi,span,l₁,l₂,cash,pay⟩
  · left;linarith
  have Kpos:0<K:=by linarith
  have cap:10^76*((2*m:ℕ):ℝ)^4≤K*(b*c)^2*H^2:=by
    linarith [show 0≤K*(b*c)^2*H^2 by positivity]
  have f:=longFrame exponential bp cp unit kp (show 2≤2*m by omega) low hi span l₁ l₂ cap
  exact afford make kp cp unit f j (by linarith [show 0≤(m:ℝ)^4 by positivity])

theorem fullOffer (make:Producer ℝ)
    (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    Offer b c K L₁ L₂:=by
  rcases le_total (min L₁ L₂) 2 with h|h
  · exact shortOffer make kp bp cp unit l r h
  exact longOffer make kp bp cp unit (le_min_iff.mp h).1 (le_min_iff.mp h).2

#print axioms fullOffer

end Junction
end RealRestart
