import FineBudget

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Spacing
open Optical.Taper.Fine
variable {a z v ε σ : ℝ} {m n p i j h : ℕ}
set_option maxHeartbeats 1600000

theorem chooseK (i:2≤p) (u:65536*p≤n) :
    ∃ k:ℕ, p≤k ∧ k≤n ∧ 3840*(p:ℝ)≤n*shrink p^k ∧
      (p:ℝ)*(1+Real.log n-Real.log p)≤16*k := by
  have e : (2:ℝ)≤p := by exact_mod_cast i
  have h : (2:ℝ)^16*p≤n := by
    norm_num
    exact_mod_cast u
  have y : 0<(p:ℝ) := by linarith
  have z : 0<(n:ℝ) := by linarith
  have b:=Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) y.ne',Real.log_pow] at b
  push_cast at b
  have m:=Real.log_le_sub_one_of_pos (div_pos z y)
  rw [Real.log_div z.ne' y.ne'] at m
  have g:=mul_le_mul_of_nonneg_right m y.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ y.ne'] at g
  let X:=(p:ℝ)*(Real.log n-Real.log p)/4
  have p₂:(p:ℝ)*2≤X:=by
    unfold X
    nlinarith [mul_le_mul_of_nonneg_left b y.le,
      mul_le_mul_of_nonneg_left logTwo y.le]
  have nx:X≤n:=by unfold X;linarith
  let k:=⌊X⌋₊
  have kl : (k:ℝ) ≤ X := Nat.floor_le (by linarith)
  have kh : X<(k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,by exact_mod_cast (show (p:ℝ)≤k by linarith),
    by exact_mod_cast (kl.trans nx),?_,?_⟩
  · rw [shrinkPower]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) y.ne',Real.log_mul z.ne' (by positivity),Real.log_exp]
    have s:=Real.log_le_log (by norm_num : (0:ℝ)<3840)
      (show (3840:ℝ)≤2^12 by norm_num)
    rw [Real.log_pow] at s
    push_cast at s
    have d : -(Real.log n-Real.log p)/4 ≤ -(k:ℝ)/(p:ℝ) := by
      apply (le_div_iff₀ y).mpr
      unfold X at kl
      linarith
    linarith
  · unfold X at p₂ kh
    linarith
#print axioms chooseK

end Spacing

end RealRestart
