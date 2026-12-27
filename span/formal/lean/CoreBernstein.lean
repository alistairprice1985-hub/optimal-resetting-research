import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Degree-five positivity certificates for the three rows in Section 7.
Each polynomial identity is checked by normalization in the real field. -/
noncomputable section
namespace SpanScale

def J (b c z : ℝ) := (2-z^4)*z-b*z^2*(1-z^2)-(1-z^2/2)*c

set_option maxHeartbeats 800000

private theorem row3part0 {z : ℝ} (hl : (48 / 125) ≤ z) (hu : z ≤ (1 / 2)) :
    0 ≤ J (63 / 20) (48 / 125) z := by
  have hp : 0 ≤ z - (48 / 125) := sub_nonneg.mpr hl
  have hq : 0 ≤ (1 / 2) - z := sub_nonneg.mpr hu
  have cert : J (63 / 20) (48 / 125) z =
      (7780314624 / 20511149) * ((1 / 2) - z)^5 +
      (76623181600 / 20511149) * (z - (48 / 125))^1 * ((1 / 2) - z)^4 +
      (219000831250 / 20511149) * (z - (48 / 125))^2 * ((1 / 2) - z)^3 +
      (280194093750 / 20511149) * (z - (48 / 125))^3 * ((1 / 2) - z)^2 +
      (342388671875 / 41022298) * (z - (48 / 125))^4 * ((1 / 2) - z)^1 +
      (82275390625 / 41022298) * (z - (48 / 125))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row3part1 {z : ℝ} (hl : (1 / 2) ≤ z) (hu : z ≤ (3 / 5)) :
    0 ≤ J (63 / 20) (48 / 125) z := by
  have hp : 0 ≤ z - (1 / 2) := sub_nonneg.mpr hl
  have hq : 0 ≤ (3 / 5) - z := sub_nonneg.mpr hu
  have cert : J (63 / 20) (48 / 125) z =
      (8425 / 2) * ((3 / 5) - z)^5 +
      (48215 / 2) * (z - (1 / 2))^1 * ((3 / 5) - z)^4 +
      54822 * (z - (1 / 2))^2 * ((3 / 5) - z)^3 +
      62326 * (z - (1 / 2))^3 * ((3 / 5) - z)^2 +
      35560 * (z - (1 / 2))^4 * ((3 / 5) - z)^1 +
      8160 * (z - (1 / 2))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row3part2 {z : ℝ} (hl : (3 / 5) ≤ z) (hu : z ≤ (67 / 100)) :
    0 ≤ J (63 / 20) (48 / 125) z := by
  have hp : 0 ≤ z - (3 / 5) := sub_nonneg.mpr hl
  have hq : 0 ≤ (67 / 100) - z := sub_nonneg.mpr hu
  have cert : J (63 / 20) (48 / 125) z =
      (816000000 / 16807) * ((67 / 100) - z)^5 +
      (4446800000 / 16807) * (z - (3 / 5))^1 * ((67 / 100) - z)^4 +
      (9709814000 / 16807) * (z - (3 / 5))^2 * ((67 / 100) - z)^3 +
      (10622224800 / 16807) * (z - (3 / 5))^3 * ((67 / 100) - z)^2 +
      (5822243615 / 16807) * (z - (3 / 5))^4 * ((67 / 100) - z)^1 +
      (1279016008 / 16807) * (z - (3 / 5))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row3part3 {z : ℝ} (hl : (67 / 100) ≤ z) (hu : z ≤ (3 / 4)) :
    0 ≤ J (63 / 20) (48 / 125) z := by
  have hp : 0 ≤ z - (67 / 100) := sub_nonneg.mpr hl
  have hq : 0 ≤ (3 / 4) - z := sub_nonneg.mpr hu
  have cert : J (63 / 20) (48 / 125) z =
      (159877001 / 4096) * ((3 / 4) - z)^5 +
      (220304695 / 1024) * (z - (67 / 100))^1 * ((3 / 4) - z)^4 +
      (973126875 / 2048) * (z - (67 / 100))^2 * ((3 / 4) - z)^3 +
      (538187125 / 1024) * (z - (67 / 100))^3 * ((3 / 4) - z)^2 +
      (1192215625 / 4096) * (z - (67 / 100))^4 * ((3 / 4) - z)^1 +
      (33046875 / 512) * (z - (67 / 100))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row3part4 {z : ℝ} (hl : (3 / 4) ≤ z) (hu : z ≤ 1) :
    0 ≤ J (63 / 20) (48 / 125) z := by
  have hp : 0 ≤ z - (3 / 4) := sub_nonneg.mpr hl
  have hq : 0 ≤ 1 - z := sub_nonneg.mpr hu
  have cert : J (63 / 20) (48 / 125) z =
      (27072 / 125) * (1 - z)^5 +
      (176851 / 125) * (z - (3 / 4))^1 * (1 - z)^4 +
      (92864 / 25) * (z - (3 / 4))^2 * (1 - z)^3 +
      (610224 / 125) * (z - (3 / 4))^3 * (1 - z)^2 +
      (399232 / 125) * (z - (3 / 4))^4 * (1 - z)^1 +
      (103424 / 125) * (z - (3 / 4))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

theorem row3 {z : ℝ} (hl : (48 / 125) ≤ z) (hu : z ≤ 1) :
    0 ≤ J (63 / 20) (48 / 125) z := by
  rcases le_total z ((1 / 2) : ℝ) with h0 | g0
  · exact row3part0 hl h0
  rcases le_total z ((3 / 5) : ℝ) with h1 | g1
  · exact row3part1 g0 h1
  rcases le_total z ((67 / 100) : ℝ) with h2 | g2
  · exact row3part2 g1 h2
  rcases le_total z ((3 / 4) : ℝ) with h3 | g3
  · exact row3part3 g2 h3
  exact row3part4 g3 hu

private theorem row4part0 {z : ℝ} (hl : (11 / 50) ≤ z) (hu : z ≤ (1 / 2)) :
    0 ≤ J 4 (11 / 50) z := by
  have hp : 0 ≤ z - (11 / 50) := sub_nonneg.mpr hl
  have hq : 0 ≤ (1 / 2) - z := sub_nonneg.mpr hu
  have cert : J 4 (11 / 50) z =
      (1811557 / 76832) * ((1 / 2) - z)^5 +
      (14645975 / 76832) * (z - (11 / 50))^1 * ((1 / 2) - z)^4 +
      (2181875 / 5488) * (z - (11 / 50))^2 * ((1 / 2) - z)^3 +
      (12426875 / 38416) * (z - (11 / 50))^3 * ((1 / 2) - z)^2 +
      (8390625 / 76832) * (z - (11 / 50))^4 * ((1 / 2) - z)^1 +
      (1171875 / 76832) * (z - (11 / 50))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row4part1 {z : ℝ} (hl : (1 / 2) ≤ z) (hu : z ≤ (3 / 5)) :
    0 ≤ J 4 (11 / 50) z := by
  have hp : 0 ≤ z - (1 / 2) := sub_nonneg.mpr hl
  have hq : 0 ≤ (3 / 5) - z := sub_nonneg.mpr hu
  have cert : J 4 (11 / 50) z =
      2625 * ((3 / 5) - z)^5 +
      11100 * (z - (1 / 2))^1 * ((3 / 5) - z)^4 +
      19010 * (z - (1 / 2))^2 * ((3 / 5) - z)^3 +
      17230 * (z - (1 / 2))^3 * ((3 / 5) - z)^2 +
      8720 * (z - (1 / 2))^4 * ((3 / 5) - z)^1 +
      2024 * (z - (1 / 2))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row4part2 {z : ℝ} (hl : (3 / 5) ≤ z) (hu : z ≤ (67 / 100)) :
    0 ≤ J 4 (11 / 50) z := by
  have hp : 0 ≤ z - (3 / 5) := sub_nonneg.mpr hl
  have hq : 0 ≤ (67 / 100) - z := sub_nonneg.mpr hu
  have cert : J 4 (11 / 50) z =
      (202400000 / 16807) * ((67 / 100) - z)^5 +
      (1110000000 / 16807) * (z - (3 / 5))^1 * ((67 / 100) - z)^4 +
      (2542910000 / 16807) * (z - (3 / 5))^2 * ((67 / 100) - z)^3 +
      (3013310000 / 16807) * (z - (3 / 5))^3 * ((67 / 100) - z)^2 +
      (1826130100 / 16807) * (z - (3 / 5))^4 * ((67 / 100) - z)^1 +
      (448113293 / 16807) * (z - (3 / 5))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row4part3 {z : ℝ} (hl : (67 / 100) ≤ z) (hu : z ≤ (3 / 4)) :
    0 ≤ J 4 (11 / 50) z := by
  have hp : 0 ≤ z - (67 / 100) := sub_nonneg.mpr hl
  have hq : 0 ≤ (3 / 4) - z := sub_nonneg.mpr hu
  have cert : J 4 (11 / 50) z =
      (448113293 / 32768) * ((3 / 4) - z)^5 +
      (2714208025 / 32768) * (z - (67 / 100))^1 * ((3 / 4) - z)^4 +
      (3311880625 / 16384) * (z - (67 / 100))^2 * ((3 / 4) - z)^3 +
      (4049535625 / 16384) * (z - (67 / 100))^3 * ((3 / 4) - z)^2 +
      (4943390625 / 32768) * (z - (67 / 100))^4 * ((3 / 4) - z)^1 +
      (1201953125 / 32768) * (z - (67 / 100))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row4part4 {z : ℝ} (hl : (3 / 4) ≤ z) (hu : z ≤ 1) :
    0 ≤ J 4 (11 / 50) z := by
  have hp : 0 ≤ z - (3 / 4) := sub_nonneg.mpr hl
  have hq : 0 ≤ 1 - z := sub_nonneg.mpr hu
  have cert : J 4 (11 / 50) z =
      (3077 / 25) * (1 - z)^5 +
      (23916 / 25) * (z - (3 / 4))^1 * (1 - z)^4 +
      (14704 / 5) * (z - (3 / 4))^2 * (1 - z)^3 +
      (110384 / 25) * (z - (3 / 4))^3 * (1 - z)^2 +
      (80512 / 25) * (z - (3 / 4))^4 * (1 - z)^1 +
      (22784 / 25) * (z - (3 / 4))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

theorem row4 {z : ℝ} (hl : (11 / 50) ≤ z) (hu : z ≤ 1) :
    0 ≤ J 4 (11 / 50) z := by
  rcases le_total z ((1 / 2) : ℝ) with h0 | g0
  · exact row4part0 hl h0
  rcases le_total z ((3 / 5) : ℝ) with h1 | g1
  · exact row4part1 g0 h1
  rcases le_total z ((67 / 100) : ℝ) with h2 | g2
  · exact row4part2 g1 h2
  rcases le_total z ((3 / 4) : ℝ) with h3 | g3
  · exact row4part3 g2 h3
  exact row4part4 g3 hu

private theorem row6part0 {z : ℝ} (hl : (3 / 25) ≤ z) (hu : z ≤ (1 / 2)) :
    0 ≤ J (109 / 25) (3 / 25) z := by
  have hp : 0 ≤ z - (3 / 25) := sub_nonneg.mpr hl
  have hq : 0 ≤ (1 / 2) - z := sub_nonneg.mpr hu
  have cert : J (109 / 25) (3 / 25) z =
      (18424752 / 2476099) * ((1 / 2) - z)^5 +
      (210529328 / 2476099) * (z - (3 / 25))^1 * ((1 / 2) - z)^4 +
      (480051300 / 2476099) * (z - (3 / 25))^2 * ((1 / 2) - z)^3 +
      (394642500 / 2476099) * (z - (3 / 25))^3 * ((1 / 2) - z)^2 +
      (123625000 / 2476099) * (z - (3 / 25))^4 * ((1 / 2) - z)^1 +
      (14453125 / 2476099) * (z - (3 / 25))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row6part1 {z : ℝ} (hl : (1 / 2) ≤ z) (hu : z ≤ (3 / 5)) :
    0 ≤ J (109 / 25) (3 / 25) z := by
  have hp : 0 ≤ z - (1 / 2) := sub_nonneg.mpr hl
  have hq : 0 ≤ (3 / 5) - z := sub_nonneg.mpr hu
  have cert : J (109 / 25) (3 / 25) z =
      4625 * ((3 / 5) - z)^5 +
      18800 * (z - (1 / 2))^1 * ((3 / 5) - z)^4 +
      29940 * (z - (1 / 2))^2 * ((3 / 5) - z)^3 +
      23892 * (z - (1 / 2))^3 * ((3 / 5) - z)^2 +
      (50288 / 5) * (z - (1 / 2))^4 * ((3 / 5) - z)^1 +
      (9648 / 5) * (z - (1 / 2))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row6part2 {z : ℝ} (hl : (3 / 5) ≤ z) (hu : z ≤ (67 / 100)) :
    0 ≤ J (109 / 25) (3 / 25) z := by
  have hp : 0 ≤ z - (3 / 5) := sub_nonneg.mpr hl
  have hq : 0 ≤ (67 / 100) - z := sub_nonneg.mpr hu
  have cert : J (109 / 25) (3 / 25) z =
      (192960000 / 16807) * ((67 / 100) - z)^5 +
      (936128000 / 16807) * (z - (3 / 5))^1 * ((67 / 100) - z)^4 +
      (1959834400 / 16807) * (z - (3 / 5))^2 * ((67 / 100) - z)^3 +
      (2215878720 / 16807) * (z - (3 / 5))^3 * ((67 / 100) - z)^2 +
      (1332292776 / 16807) * (z - (3 / 5))^4 * ((67 / 100) - z)^1 +
      (333063649 / 16807) * (z - (3 / 5))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row6part3 {z : ℝ} (hl : (67 / 100) ≤ z) (hu : z ≤ (3 / 4)) :
    0 ≤ J (109 / 25) (3 / 25) z := by
  have hp : 0 ≤ z - (67 / 100) := sub_nonneg.mpr hl
  have hq : 0 ≤ (3 / 4) - z := sub_nonneg.mpr hu
  have cert : J (109 / 25) (3 / 25) z =
      (333063649 / 32768) * ((3 / 4) - z)^5 +
      (2045918781 / 32768) * (z - (67 / 100))^1 * ((3 / 4) - z)^4 +
      (2568458325 / 16384) * (z - (67 / 100))^2 * ((3 / 4) - z)^3 +
      (3251358125 / 16384) * (z - (67 / 100))^3 * ((3 / 4) - z)^2 +
      (4113453125 / 32768) * (z - (67 / 100))^4 * ((3 / 4) - z)^1 +
      (1034765625 / 32768) * (z - (67 / 100))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

private theorem row6part4 {z : ℝ} (hl : (3 / 4) ≤ z) (hu : z ≤ 1) :
    0 ≤ J (109 / 25) (3 / 25) z := by
  have hp : 0 ≤ z - (3 / 4) := sub_nonneg.mpr hl
  have hq : 0 ≤ 1 - z := sub_nonneg.mpr hu
  have cert : J (109 / 25) (3 / 25) z =
      (2649 / 25) * (1 - z)^5 +
      (21728 / 25) * (z - (3 / 4))^1 * (1 - z)^4 +
      (70336 / 25) * (z - (3 / 4))^2 * (1 - z)^3 +
      (110112 / 25) * (z - (3 / 4))^3 * (1 - z)^2 +
      (82944 / 25) * (z - (3 / 4))^4 * (1 - z)^1 +
      (24064 / 25) * (z - (3 / 4))^5 := by
    unfold J
    ring
  rw [cert]
  positivity

theorem row6 {z : ℝ} (hl : (3 / 25) ≤ z) (hu : z ≤ 1) :
    0 ≤ J (109 / 25) (3 / 25) z := by
  rcases le_total z ((1 / 2) : ℝ) with h0 | g0
  · exact row6part0 hl h0
  rcases le_total z ((3 / 5) : ℝ) with h1 | g1
  · exact row6part1 g0 h1
  rcases le_total z ((67 / 100) : ℝ) with h2 | g2
  · exact row6part2 g1 h2
  rcases le_total z ((3 / 4) : ℝ) with h3 | g3
  · exact row6part3 g2 h3
  exact row6part4 g3 hu

#print axioms row3
#print axioms row4
#print axioms row6
end SpanScale

