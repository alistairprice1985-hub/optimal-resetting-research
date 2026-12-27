import GapFinite
import Mathlib.Analysis.Real.Pi.Bounds

/-! The exact comparison between neighboring Laguerre bounds. -/

noncomputable section
open Polynomial Real
namespace BrownianSpan

def tiltBound (m : ℕ) : ℝ := (33/50:ℝ)/m

theorem tiltPositive {m : ℕ} (hm : 2 ≤ m) : 0 < tiltBound m := by
  have h : 0 < m := by omega
  unfold tiltBound
  positivity

theorem tiltTimes {m : ℕ} (hm : 2 ≤ m) : tiltBound m * (m:ℝ) = 33/50 := by
  have h : 0 < m := by omega
  exact div_mul_cancel₀ _ (by positivity)

theorem tiltSmall {m : ℕ} (hm : 2 ≤ m) : tiltBound m ≤ (0.33 : ℝ) := by
  have p := tiltPositive hm
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left a p.le, tiltTimes hm]

theorem tiltCap {m : ℕ} {ν b : ℝ} (hm : 2 ≤ m) (hp : 0 ≤ ν) (hn : ν ≤ tiltBound m)
    (hb : b ≤ 4*(m:ℝ)) : ν*b ≤ 2.64 := by
  have t := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg m)
  linarith only [mul_le_mul_of_nonneg_left hb hp, t, tiltTimes hm]

theorem tiltSum {m : ℕ} {ν u ℓ : ℝ} (hm : 2 ≤ m) (hp : 0 ≤ ν) (hn : ν ≤ tiltBound m)
    (hu : u ≤ 4*(m:ℝ)) (hℓ : ℓ ≤ 1) : ν*(u+ℓ) < π := by
  linarith only [tiltCap hm hp hn hu, mul_le_mul_of_nonneg_left hℓ hp, hn, tiltSmall hm, pi_gt_d2]

theorem tiltQuadratic {m : ℕ} {ν u ℓ y : ℝ} (hm : 2 ≤ m) (hp : 0 ≤ ν)
    (hn : ν ≤ tiltBound m) (hu : u ≤ 4*(m:ℝ)) (hℓ : ℓ ≤ 1) (hl : ℓ ≤ y) (hy : y ≤ u) :
    ℓ*(1-ν*ℓ/π) ≤ y*(1-ν*y/π) := by
  have h := tiltSum hm hp hn (hy.trans hu) hℓ
  have h₁ : 0 ≤ 1-ν*(y+ℓ)/π :=
    sub_nonneg.mpr ((div_le_one pi_pos).mpr h.le)
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr hl) h₁]

theorem ratio {m : ℕ} {b v ℓ : ℝ} (hm : 2 ≤ m) (hl : 0 < ℓ) (hℓ : ℓ ≤ 1)
    (hv : v ≤ 4*(m:ℝ)) (gap : 1 < v-b) :
    b / (ℓ*(1-tiltBound m*ℓ/π)) < v/ℓ := by
  have p := tiltPositive hm
  have q := tiltSmall hm
  have c : v * tiltBound m * ℓ < π := by
    have c₁ := tiltCap hm p.le le_rfl hv
    have t := mul_le_mul_of_nonneg_right c₁ hl.le
    linarith only [t,hℓ,pi_gt_d2]
  have d : 0 < 1-tiltBound m*ℓ/π := by
    apply sub_pos.mpr
    apply (div_lt_one pi_pos).mpr
    linarith only [mul_le_mul_of_nonneg_left hℓ p.le,q,pi_gt_d2]
  rw [div_lt_div_iff₀ (mul_pos hl d) hl, ← mul_assoc, mul_right_comm v ℓ]
  apply (mul_lt_mul_iff_left₀ hl).mpr
  have hc := (div_lt_one pi_pos).mpr c
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [gap,hc]

theorem lagRatio {m : ℕ} {ι : Type*} {v b a ℓ : ℝ} {r : ι → ℝ} {s : Finset ι}
    (hm : 2 ≤ m) (hl : 0 < ℓ) (hℓ : ℓ ≤ 1)
    (hv : 0 < v) (hb : b < v) (hr : ∀ i ∈ s, r i < b) (ha : a ≠ 0)
    (fac : lag (m+1) = (X-C v) * (C a * (∏ i ∈ s, (X-C (r i)))))
    (critical : eval b (lagOne m) = 0) :
    b / (ℓ*(1-tiltBound m*ℓ/π)) < v/ℓ := by
  have zero : eval v (lag (m+1)) = 0 := by
    rw [fac, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  exact ratio hm hl hℓ (lagBound hm zero).le (lagGap hv hb hr ha fac critical)

#print axioms tiltQuadratic
#print axioms lagRatio
end BrownianSpan
