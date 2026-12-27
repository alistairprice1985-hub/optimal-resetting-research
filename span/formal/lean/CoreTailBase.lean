import ZUnicity
import Mathlib.Data.Real.Sqrt

/-!
The cumulative distribution and the expected truncated distance.
A law is the exact finite probability law used by the contact lemmas.
-/
noncomputable section
open Finset Real
namespace ResetSpanCheck.CoreTail
variable {s : Finset ℝ} {p : ℝ → ℝ} {a B x : ℝ}

def cdf (s : Finset ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, if i ≤ x then p i else 0

def mean (s : Finset ℝ) (p : ℝ → ℝ) : ℝ := ∑ i ∈ s, p i * i

def lowerMean (s : Finset ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, if i ≤ x then p i * i else 0

def potential (s : Finset ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, p i * min x i

def CDF (s : Finset ℝ) (p : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x : ℝ, a ≤ x → cdf s p x * (mean s p - a/2) ≤ 2*(x-a/2)

theorem cdfBounds (u : Law s p) (x : ℝ) :
    0 ≤ cdf s p x ∧ cdf s p x ≤ 1 := by
  constructor
  · apply sum_nonneg
    intro i hi
    split
    · exact (u.prob i hi).le
    · exact le_rfl
  · rw [← u.total]
    apply sum_le_sum
    intro i hi
    split
    · exact le_rfl
    · exact (u.prob i hi).le

theorem meanUpper (u : Law s p) (hB : ∀ i ∈ s, i ≤ B) (x : ℝ) :
    mean s p ≤ cdf s p x*x + (1-cdf s p x)*B := by
  calc
    mean s p ≤ ∑ i ∈ s, ((if i ≤ x then p i else 0)*x +
        (p i - (if i ≤ x then p i else 0))*B) := by
      apply sum_le_sum
      intro i hi
      by_cases h : i ≤ x
      · simpa [h] using mul_le_mul_of_nonneg_left h (u.prob i hi).le
      · simpa [h] using mul_le_mul_of_nonneg_left (hB i hi) (u.prob i hi).le
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, u.total]; rfl

theorem meanLower (u : Law s p) (ha : ∀ i ∈ s, a ≤ i) : a ≤ mean s p := by
  have h : ∑ i ∈ s, p i*a ≤ mean s p :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (u.prob i hi).le
  rwa [← sum_mul, u.total, one_mul] at h

theorem lowerMeanZero (ha : ∀ i ∈ s, a ≤ i) (hx : x < a) :
    lowerMean s p x = 0 := by
  exact sum_eq_zero (fun i hi => if_neg (not_le.mpr (hx.trans_le (ha i hi))))

theorem potentialBelow (u : Law s p) (ha : ∀ i ∈ s, a ≤ i) (hx : x ≤ a) :
    potential s p x = x := by
  calc
    _ = ∑ i ∈ s, p i * x := sum_congr rfl (fun i hi => by rw [min_eq_left (hx.trans (ha i hi))])
    _ = x := by rw [←sum_mul, u.total, one_mul]

theorem potentialNonneg (u : Law s p) (hx : 0 ≤ x) : 0 ≤ potential s p x :=
  sum_nonneg fun i hi => mul_nonneg (u.prob i hi).le (le_min hx (u.positive i hi).le)

theorem potentialSplit (u : Law s p) (x : ℝ) :
    potential s p x = lowerMean s p x + (1-cdf s p x)*x := by
  unfold potential cdf lowerMean
  rw [← u.total, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h : i ≤ x
  · simp [h]
  · simp [h,min_eq_left (le_of_not_ge h)]

theorem truncatedBound (u : Law s p) (x : ℝ) :
    lowerMean s p x ≤ cdf s p x * potential s p x := by
  have h : lowerMean s p x ≤ cdf s p x * x := by
    unfold cdf lowerMean
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    by_cases e : i ≤ x
    · simp only [if_pos e]
      exact mul_le_mul_of_nonneg_left e (u.prob i hi).le
    · simp [e]
  rw [potentialSplit u]
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (cdfBounds u x).2)]

theorem tailPoint (u : Law s p) (ha : ∀ i ∈ s, a ≤ i) (ap : 0 < a)
    (hc : CDF s p a) (ax : a ≤ x) :
    lowerMean s p x * (mean s p - a/2) ≤ 2*(x-a/2)*potential s p x := by
  have pos : 0 ≤ mean s p - a/2 := by linarith [meanLower u ha]
  calc
    _ ≤ (cdf s p x * potential s p x) * (mean s p - a/2) :=
      mul_le_mul_of_nonneg_right (truncatedBound u x) pos
    _ = (cdf s p x * (mean s p - a/2)) * potential s p x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hc x ax) (potentialNonneg u (ap.le.trans ax))

theorem cdfOfSegment (u : Law s p) (ap : 0 < a) (top : ∀ i ∈ s, i ≤ B)
    (h : ∀ x : ℝ, a ≤ x → x ≤ B →
      cdf s p x * (cdf s p x*x + (1-cdf s p x)*B - a/2) ≤ 2*(x-a/2)) :
    CDF s p a := by
  intro x ax
  have cp := (cdfBounds u x).1
  have cm := (cdfBounds u x).2
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (meanUpper u top x) _) cp) ?_
  by_cases hx : x ≤ B
  · exact h x ax hx
  · have e := mul_le_mul_of_nonneg_right (le_of_not_ge hx) (sub_nonneg.mpr cm)
    have q : cdf s p x*x + (1-cdf s p x)*B - a/2 ≤ x-a/2 := by linarith only [e]
    exact (mul_le_mul_of_nonneg_left q cp).trans (mul_le_mul_of_nonneg_right
      (show cdf s p x ≤ 2 by linarith) (by linarith))

end ResetSpanCheck.CoreTail
