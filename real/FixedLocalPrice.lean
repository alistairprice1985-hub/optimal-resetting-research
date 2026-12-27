import FixedOffer

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

open Optical.Taper.Fixed Set Filter Topology
variable {B Z A r:ℝ} {f w v:ℝ→ℝ} {qs:List ℝ}

theorem phiBudget (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    (p:K*(b*c)^2*(min L₁ L₂)^2≤10^210*(1+(n:ℝ))^4) :
    (b*c)^3*Phi K L₁ L₂≤10^54*(1+(n:ℝ)):=by
  have z:=mul_pos bp cp
  have s:=bcCap bp cp unit
  have k:0<K:=by linarith
  have h:=simpleLog kp l r
  have j:=(bridgeFourth (show 0≤K^(1/4:ℝ)*Real.sqrt (scaleLog K L₁ L₂) by positivity)).2
  rw [quartic kp h.1] at j
  have u:=pow_le_pow_left₀ h.1 h.2.2 2
  have w:(b*c)^12≤(b*c)^2:=pow_le_pow_of_le_one z.le s (by decide)
  have a:=mul_le_mul w u (sq_nonneg _) (show 0≤(b*c)^2 by positivity)
  have t:=mul_le_mul_of_nonneg_left a k.le
  have e:=mul_le_mul_of_nonneg_left j (show 0≤(b*c)^12 by positivity)
  have i:1≤(1+(n:ℝ))^4:=one_le_pow₀ (by simp)
  unfold Phi
  apply unquartic (by positivity)
  rw [mul_pow,←pow_mul,show 3*4=12 by decide,mul_pow]
  linarith [show (b*c)^12≤1 from pow_le_one₀ z.le s]

#print axioms phiBudget

end Junction
end RealRestart
