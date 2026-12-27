import CoreTailTiny
import CoreSmall

/-! Finite upper bounds for the exponential at the extreme nodes. -/
noncomputable section
open Real Finset
namespace ResetSpanCheck.TinyRule

theorem taylorUpper {n : ℕ} {x : ℝ} (xp : 0 ≤ x) (hx : x/(n.succ : ℝ) ≤ 1/2) :
    exp x ≤ (∑ m ∈ range n, x^m/m.factorial) + x^n/n.factorial*2 := by
  have ex : |x|/(n.succ : ℝ) ≤ 1/2 := by rwa [abs_of_nonneg xp]
  have cx : ‖(x:ℂ)‖/(n.succ : ℝ) ≤ 1/2 := mod_cast ex
  have b : |exp x - ∑ m ∈ range n, x^m/m.factorial| ≤ |x|^n/n.factorial*2 := by
    convert Complex.exp_bound' cx using 2 <;> norm_cast
  rw [abs_of_nonneg xp] at b
  linarith only [(abs_le.mp b).2]

#print axioms taylorUpper
end ResetSpanCheck.TinyRule
