import PhysicalCount

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

/-- Replacing K by K z² costs at most a factor of two in the logarithm
once K z⁴ ≥ 1. -/
theorem reduceLog (kp:1≤K) (l:0<L₁) (r:0<L₂) (p:0<z) (h:1≤K*z^4) :
    1≤K*z^2 ∧ 0≤scaleLog K L₁ L₂ ∧ scaleLog K L₁ L₂≤2*scaleLog (K*z^2) L₁ L₂:=by
  have k:0<K:=by linarith
  have j:K≤(K*z^2)^2:=by
    linarith [mul_le_mul_of_nonneg_left h k.le]
  have u:0<K*z^2:=by positivity
  have w:1≤K*z^2:=by nlinarith
  have a:0<min K (min L₁ L₂):=lt_min k (lt_min l r)
  have b:0<min (K*z^2) (min L₁ L₂):=lt_min u (lt_min l r)
  have v:1+min K (min L₁ L₂)≤(1+min (K*z^2) (min L₁ L₂))^2:=by
    rcases le_total (K*z^2) (min L₁ L₂) with i|i
    · rw [min_eq_left i]
      linarith [min_le_left K (min L₁ L₂)]
    rw [min_eq_right i]
    have d:=lt_min l r
    linarith [min_le_right K (min L₁ L₂),sq_nonneg (min L₁ L₂)]
  have e:=Real.log_le_log (show 0<1+min K (min L₁ L₂) by linarith) v
  rw [Real.log_pow] at e
  norm_num at e
  exact ⟨w,Real.log_nonneg (by linarith),e⟩

theorem simpleLog (kp:1≤K) (l:0<L₁) (r:0<L₂) :
    0≤scaleLog K L₁ L₂ ∧ scaleLog K L₁ L₂≤K ∧ scaleLog K L₁ L₂≤min L₁ L₂:=by
  have a:=lt_min (show 0<K by linarith) (lt_min l r)
  have v:=Real.log_le_sub_one_of_pos (show 0<1+min K (min L₁ L₂) by linarith)
  refine ⟨Real.log_nonneg (by linarith),?_,?_⟩ <;> unfold scaleLog
  · linarith [min_le_left K (min L₁ L₂)]
  linarith [min_le_right K (min L₁ L₂)]

#print axioms reduceLog

end Junction
end RealRestart
