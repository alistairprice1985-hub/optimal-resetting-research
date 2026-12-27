import PhysicalPhi

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

def stock (K d e:ℝ):=K*(min 1 (min d e))^2

theorem lengthBound (kp:1≤K) (l:0<L₁) (r:0<L₂) :
    Phi K L₁ L₂≤2+stock K L₁ L₂:=by
  have v:=lt_min l r
  let u:=min 1 (min L₁ L₂)
  have o : 0<u:=lt_min zero_lt_one v
  have a:0<K:=by linarith
  have p:0<stock K L₁ L₂:=mul_pos a (pow_pos o 2)
  have e:=lt_min a v
  have s:0≤scaleLog K L₁ L₂:=Real.log_nonneg (by linarith)
  have i:scaleLog K L₁ L₂≤ min K (min L₁ L₂):=by
    simpa [scaleLog] using Real.log_le_sub_one_of_pos
      (show 0<1+min K (min L₁ L₂) by linarith)
  have z:scaleLog K L₁ L₂≤u*(1+stock K L₁ L₂):=by
    by_cases h:1≤min L₁ L₂
    · unfold u stock
      rw [min_eq_left h]
      linarith [min_le_left K (min L₁ L₂)]
    have h₁ : u=min L₁ L₂:=min_eq_right (by linarith)
    have h₂ := min_le_right K (min L₁ L₂)
    linarith [mul_pos o p]
  have g:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s z 2) a.le
  rw [mul_pow,←mul_assoc] at g
  have j: K ^ (1/4:ℝ) * Real.sqrt (scaleLog K L₁ L₂)≤1+stock K L₁ L₂:=by
    apply unquartic (by positivity)
    rw [quartic kp s]
    apply g.trans
    change stock K L₁ L₂*(1+stock K L₁ L₂)^2≤_
    rw [show (1+stock K L₁ L₂)^4=(1+stock K L₁ L₂)^2*(1+stock K L₁ L₂)^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (stock K L₁ L₂)]) (by positivity)
  unfold Phi
  linarith

theorem log4mul (q:1≤x) (j:y≤2+x) (p:0<y) :
    1+Real.log y ≤ 4+Real.log x:=by
  have a:=Real.log_le_log p (show y≤4*x by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at a
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
#print axioms lengthBound

end Spacing

end RealRestart
