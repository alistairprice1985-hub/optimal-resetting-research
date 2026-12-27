import CoreBernstein

/-! The inequality at every z, with the special equality for m = 3. -/
noncomputable section
namespace SpanScale

variable {b c z y B C : ℝ}

theorem quinticUpper (hz : 0 ≤ z) (hu : z ≤ 1) (hy : z ≤ y)
    (hb : b ≤ B) (hc : c ≤ C) (hj : 0 ≤ J B C z) :
    b*z^2*(1-z^2) + (1-z^2/2)*c ≤ (2-z^4)*y := by
  have z2 : z^2 ≤ 1 := by nlinarith
  have z4 : z^4 ≤ 1 := by nlinarith [sq_nonneg (z^2), mul_self_le_mul_self (sq_nonneg z) z2]
  have bnd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (sq_nonneg z)) (sub_nonneg.mpr z2)
  have cd := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1-z^2/2 by linarith)
  have yd := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2-z^4 by linarith)
  unfold J at hj
  linarith only [bnd, cd, hj, yd]

theorem quinticSmall (hz : 0 ≤ z) (hy : z ≤ y) (hc : c ≤ y)
    (hb : b*z ≤ 1) (hs : z^2 ≤ 1/2) :
    b*z^2*(1-z^2) + (1-z^2/2)*c ≤ (2-z^4)*y := by
  have z1 : 0 ≤ 1-z^2 := by linarith
  have byz : b*z^2*(1-z^2) ≤ y := by
    calc
      _ = b*z * (z*(1-z^2)) := by ring
      _ ≤ 1 * (z*(1-z^2)) := mul_le_mul_of_nonneg_right hb (mul_nonneg hz z1)
      _ ≤ y := by nlinarith only [hy, mul_nonneg hz (sq_nonneg z)]
  have cd := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1-z^2/2 by linarith)
  have z4 : z^4 ≤ z^2/2 := by nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg z)]
  linarith only [byz, cd, mul_le_mul_of_nonneg_right z4 (hz.trans hy)]

theorem quinticThree (hz : 0 ≤ z) (hs : z ≤ 48/125)
    (hb : b ≤ 63/20) (he : c = 48/125) (hc : c ≤ y) :
    b*z^2*(1-z^2) + (1-z^2/2)*c ≤ (2-z^4)*y := by
  subst c
  have z2 : z^2 ≤ (48/125:ℝ)^2 := by nlinarith
  have z4 : z^4 ≤ 1 := by nlinarith [mul_self_le_mul_self (sq_nonneg z) z2]
  have bnd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (sq_nonneg z)) (show 0 ≤ 1-z^2 by linarith)
  have yd := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2-z^4 by linarith)
  have t : 0 ≤ 63/20 - (48/125:ℝ)/2 - (63/20-48/125)*((48/125)^2+z^2) := by
    linarith
  have g := mul_nonneg (sub_nonneg.mpr z2) t
  nlinarith only [bnd, yd, g]

theorem quintic (rows : (b ≤ 63/20 ∧ c = 48/125) ∨ (b ≤ 4 ∧ c ≤ 11/50) ∨
    (b ≤ 109/25 ∧ c ≤ 3/25)) (hz : 0 ≤ z) (hu : z ≤ 1) (hy : z ≤ y) (hc : c ≤ y) :
    b*z^2*(1-z^2) + (1-z^2/2)*c ≤ (2-z^4)*y := by
  rcases rows with ⟨hb, he⟩ | ⟨hb, he⟩ | ⟨hb, he⟩
  · rcases le_total (48/125 : ℝ) z with h | h
    · exact quinticUpper hz hu hy hb he.le (row3 h hu)
    · exact quinticThree hz h hb he hc
  · rcases le_total (11/50 : ℝ) z with h | h
    · exact quinticUpper hz hu hy hb he (row4 h hu)
    · apply quinticSmall hz hy hc
      · nlinarith only [mul_le_mul_of_nonneg_right hb hz, h]
      · nlinarith
  · rcases le_total (3/25 : ℝ) z with h | h
    · exact quinticUpper hz hu hy hb he (row6 h hu)
    · apply quinticSmall hz hy hc
      · nlinarith only [mul_le_mul_of_nonneg_right hb hz, h]
      · nlinarith

#print axioms quintic
end SpanScale
