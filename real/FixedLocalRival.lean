import FixedRange
import Rival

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

/-- For a sufficiently short arm the guaranteed level lies above a
specific attainable mean. No restriction is needed on the longer arm. -/
theorem beat (kp:1≤K) (tiny:10^96*X<(b*c)^4)
    (h:K*(b*c)^2≤10^42*B) (zp:0<Z) (zq:Z≤1) (p:0<B)
    (eq:Z*x=B) (u:y^2≤10^12*K^2*X) : y<x:=by
  have pk:0<K:=by linarith
  have px:0<x:=(mul_pos_iff_of_pos_left zp).mp (by linarith)
  have hx:B≤x:=by linarith [mul_le_mul_of_nonneg_right zq px.le]
  have j:=pow_le_pow_left₀ (show 0≤K*(b*c)^2 by positivity) h 2
  have v:=mul_lt_mul_of_pos_left tiny (show 0<K^2 by positivity)
  have w:=pow_le_pow_left₀ p.le hx 2
  have s:y^2<x^2:=by linarith
  by_contra! a
  exact not_le.mpr s (pow_le_pow_left₀ px.le a 2)

theorem enoughMass (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (xp:0<X) (x1:X≤1)
    (big:10^210<K*(b*c)^2*X^2) : 1≤K*X:=by
  have i:0<K:=by linarith
  have j:0<b*c:=mul_pos bp cp
  have l:b*c≤1:=by nlinarith [sq_nonneg (b-c)]
  have q: (b*c)^2*X≤1:=by
    have v:(b*c)^2≤1:=pow_le_one₀ j.le l
    linarith [mul_le_mul_of_nonneg_right v xp.le]
  have a:=mul_le_mul_of_nonneg_left q (show 0≤K*X by positivity)
  linarith

#print axioms beat

end Junction
end RealRestart
