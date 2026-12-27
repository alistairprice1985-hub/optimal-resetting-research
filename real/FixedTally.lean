import FixedLog
import FixedReduction
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

/-- The score after the position-dependent factor is removed. -/
def need (K L₁ L₂ z:ℝ) :=
  z^12*(K*min ((scaleLog K L₁ L₂)^2) (joint L₁ L₂/z))

theorem jointEq (d e:ℝ) : joint d e = min d e * (max d e)^2:=by
  unfold joint
  rcases le_total d e with h|h
  · rw [min_eq_left h,max_eq_right h];ring
  rw [min_eq_right h,max_eq_left h];ring

theorem useLog (kp:1≤K) (zp:0<z) (zs:z≤1) :
    need K L₁ L₂ z ≤ K*z^2*(scaleLog K L₁ L₂)^2:=by
  have p:0<K:=by linarith
  unfold need
  calc
    _ ≤ z^12*(K*(scaleLog K L₁ L₂)^2):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) p.le)
        (by positivity)
    _ ≤ z^2*(K*(scaleLog K L₁ L₂)^2):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_of_le_one zp.le zs (by decide)
    _ = _ := by ring

theorem useJoint (kp:1≤K) (zp:0<z) (zs:z≤1) (l:0<L₁) (r:0<L₂) :
    need K L₁ L₂ z ≤ K*z^2*joint L₁ L₂:=by
  have p:0<K:=by linarith
  have j:0<joint L₁ L₂:=by unfold joint;positivity
  unfold need
  calc
    _ ≤ z^12*(K*(joint L₁ L₂/z)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) p.le)
        (by positivity)
    _ = z^11*(K*joint L₁ L₂):=by field_simp
    _ ≤ z^2*(K*joint L₁ L₂):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_of_le_one zp.le zs (by decide)
    _ = _ := by ring

theorem smallNeed (kp:1≤K) (zp:0<z) (l:0<L₁) (r:0<L₂) (cheap:K*z^4≤1) :
    need K L₁ L₂ z ≤ 1:=by
  have p:0<K:=by linarith
  have h:=simpleLog kp l r
  have s:=pow_le_pow_left₀ h.1 h.2.1 2
  unfold need
  calc
    _ ≤ z^12*(K*K^2):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans s) p.le
    _ = (K*z^4)^3:=by ring
    _ ≤ 1:=pow_le_one₀ (by positivity) cheap

#print axioms smallNeed
#print axioms useJoint

end Junction
end RealRestart
