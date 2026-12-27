import FixedFront

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

theorem frontLimit (kp:1≤K) (bp:0<b) (half:1≤2*c) (l:0<L₁) (r:0<L₂)
    (h:(n:ℝ)^4≤10^87*(1+K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c)))) :
    (n:ℝ)^4≤10^88*(1+front K b L₁ L₂):=by
  have m:=simpleLog kp l r
  have j:=pow_le_pow_left₀ m.1 m.2.2 2
  have u:0≤joint L₁ L₂:=by unfold joint;positivity
  have p:0<c:=by linarith
  have t:joint L₁ L₂/(b*c)≤2*(joint L₁ L₂/b):=by
    rw [←div_div]
    apply (div_le_iff₀ p).mpr
    linarith [mul_le_mul_of_nonneg_left half (div_nonneg u bp.le)]
  have f : min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/(b*c)) ≤
      2*min ((min L₁ L₂)^2) (joint L₁ L₂/b):=by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
    exact min_le_min (by linarith [sq_nonneg (min L₁ L₂)]) t
  have k:0≤K:=by linarith
  have q:=mul_le_mul_of_nonneg_left f k
  have v:=mul_nonneg k (le_min (sq_nonneg (min L₁ L₂)) (div_nonneg u bp.le))
  unfold front
  linarith

#print axioms frontLimit

end Junction
end RealRestart
