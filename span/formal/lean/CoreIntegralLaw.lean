import CoreIntegral

/-! The law in the quadrature formula and in its clipped weight is the same. -/
noncomputable section
open MeasureTheory Set
namespace BrownianSpan.Layout

variable {n : ℕ} (d : Layout n)

def meanSite := ∑ i, d.p i * d.x i

def massAtMost (t : ℝ) := ∑ i, d.p i * (if d.x i ≤ t then 1 else 0)

def past (t : ℝ) := ∑ i, d.p i * (if d.x i ≤ t then d.x i else 0)

def clipped (t : ℝ) := ∑ i, d.p i * min t (d.x i)

theorem lowerMean {a : ℝ} (lo : ∀ i, a ≤ d.x i) : a ≤ d.meanSite := by
  calc
    a = ∑ i, d.p i*a := by rw [←Finset.sum_mul,d.total,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (lo i) (d.prob i).le)

theorem clippedNonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ d.clipped t :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (d.prob i).le (le_min ht (d.pos i).le))

theorem massLe (t : ℝ) : d.massAtMost t ≤ 1 := by
  refine le_trans ?_ d.total.le
  apply Finset.sum_le_sum
  intro i _
  split
  · simp
  · simpa using (d.prob i).le

theorem pastLe (t : ℝ) : d.past t ≤ t*d.massAtMost t := by
  rw [massAtMost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases z : d.x i ≤ t
  · simp only [if_pos z,mul_one]
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_left z (d.prob i).le
  · simp [z]

theorem clippedIdentity (t : ℝ) :
    d.clipped t = d.past t + t*(1-d.massAtMost t) := by
  rw [past,massAtMost,←d.total,←Finset.sum_sub_distrib,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d.x i ≤ t
  · simp [h,d.total]
  · simp [h,min_eq_left (le_of_not_ge h),mul_comm]

theorem pastBound (t : ℝ) :
    d.past t ≤ d.massAtMost t * d.clipped t := by
  rw [clippedIdentity]
  nlinarith only [mul_le_mul_of_nonneg_right (d.pastLe t) (sub_nonneg.mpr (d.massLe t))]

theorem belowFirst {t a : ℝ} (lo : ∀ i, a ≤ d.x i) (ht : t < a) :
    d.past t = 0 ∧ d.clipped t = t := by
  have e (i) : ¬ d.x i ≤ t := not_le.mpr (ht.trans_le (lo i))
  have r : d.past t = 0 := by simp [past,e]
  exact ⟨r, by simp [clippedIdentity,r,massAtMost,e]⟩

theorem tailSign {a : ℝ} (ha : 0 < a) (lo : ∀ i, a ≤ d.x i)
    (cdf : ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2))
    {U : ℝ → ℝ} (pos : ∀ t, a ≤ t → 0 ≤ U t) {t : ℝ} (ht : a ≤ t) :
    (d.meanSite-a/2)*(d.past t*U t) ≤
      2*(d.clipped t*(t*U t)) - a*(d.clipped t*U t) := by
  have p : 0 ≤ d.meanSite-a/2 := by linarith only [d.lowerMean lo,ha]
  have tpos := (ha.le.trans ht)
  have k := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (d.pastBound t) p) (pos t ht)
  have m := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cdf t ht) (d.clippedNonneg tpos)) (pos t ht)
  linarith only [k,m]

#print axioms tailSign
end BrownianSpan.Layout
