import FixedOffer
import FixedUpper

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

/-- Growth law expressed using only K and the two lengths. -/
def psi (K L₁ L₂:ℝ) :=
  1+(K*min ((Real.log (1+min K (min L₁ L₂)))^2)
    (min L₁ L₂*(max L₁ L₂)^2))^(1/4:ℝ)

theorem psiCompare (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    psi K L₁ L₂≤fixedScale K b c L₁ L₂ ∧
    (b*c)^(1/4:ℝ)*fixedScale K b c L₁ L₂≤psi K L₁ L₂:=by
  have p:=mul_pos bp cp
  have q:=bcCap bp cp unit
  have k:0<K:=by linarith
  have j:0<joint L₁ L₂:=by unfold joint;positivity
  have s:joint L₁ L₂≤joint L₁ L₂/(b*c):=
    (le_div_iff₀ p).mpr (by simpa using mul_le_mul_of_nonneg_left q j.le)
  unfold psi fixedScale
  rw [←jointEq]
  constructor
  · exact add_le_add le_rfl (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl s) k.le) (by norm_num))
  have i:(b*c)^(1/4:ℝ)≤1:=Real.rpow_le_one p.le q (by norm_num)
  rw [mul_add,mul_one,←Real.mul_rpow p.le (by positivity)]
  apply add_le_add i
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ k.le
  apply le_min
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) p.le).trans
    simpa using mul_le_mul_of_nonneg_right q (sq_nonneg (scaleLog K L₁ L₂))
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) p.le).trans
  exact (mul_div_cancel₀ _ p.ne').le

#print axioms psiCompare

end Junction
end RealRestart
