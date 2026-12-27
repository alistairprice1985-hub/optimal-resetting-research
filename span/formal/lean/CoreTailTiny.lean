import CoreTailSigns
import CoreTailIsolate
import CoreTailFrequency

/-!
Exact restrictions for saturated flat laws on two and three sites.
The only numerical inputs are intervals for the normalization frequency.
-/
noncomputable section
open Real ResetSpanCheck ResetSpanCheck.TinyRule
namespace BrownianSpan.Layout

theorem window2 (d : Layout 2) {ν : ℝ}
    (low : 23/100 ≤ ν) (high : ν ≤ 47/200)
    (he : d.time 1 = 1/ν^2) (flat : d.Flat 2) :
    ∀ i, 1180/1000 < d.x i ∧ d.x i < 4320/1000 := by
  have hn : 0 < ν := by linarith
  have e := d.flatMiss hn he (by decide : 0 < 2) flat
  let w := 1 - F d.tailSites d.weights 1
  have we : w*(ν^2+1) = 1 := ExpBound.weightEq e rfl
  have l : 947/1000 ≤ w := by
    apply le_of_mul_le_mul_right _ (show 0 < ν^2+1 by positivity)
    rw [we]
    nlinarith only [pow_le_pow_left₀ hn.le high 2]
  have h : w ≤ 950/1000 := by
    apply le_of_mul_le_mul_right _ (show 0 < ν^2+1 by positivity)
    rw [we]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23/100) low 2]
  intro i
  have root : q₂ w (d.x i) = 0 :=
    isolate2 d.asLaw d.cardSites (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (orth2 (pow_pos hn 2) e rfl)
  constructor
  · by_contra! bad
    have r := lower2 (sub_nonneg.mpr l) (sub_nonneg.mpr bad)
    rw [show 947/1000+(w-947/1000)=w by ring,sub_sub_cancel,root] at r
    exact lt_irrefl _ r
  · by_contra! bad
    have r := upper2 (sub_nonneg.mpr h) (by linarith) (sub_nonneg.mpr bad)
    rw [sub_sub_cancel, show 4320/1000 + (d.x i-4320/1000) = d.x i by ring, root] at r
    exact lt_irrefl _ r

theorem span2 (d : Layout 2) {ν : ℝ}
    (low : 23/100 ≤ ν) (high : ν ≤ 47/200)
    (he : d.time 1 = 1/ν^2) (flat : d.Flat 2) (i j : Fin 2) :
    d.x i / d.x j < 37/10 := by
  rw [div_lt_iff₀ (d.pos j)]
  linarith only [(d.window2 low high he flat i).2, (d.window2 low high he flat j).1]

theorem window3 (d : Layout 3) {ν : ℝ}
    (low : 14/100 ≤ ν) (high : ν ≤ 31/200)
    (he : d.time 1 = 1/ν^2) (flat : d.Flat 3) :
    ∀ i, 900/1000 < d.x i ∧ d.x i < 7370/1000 := by
  have hn : 0 < ν := by linarith
  have e := d.flatMiss hn he (by decide : 0 < 3) flat
  let w := 1 - F d.tailSites d.weights 1
  have we : w*(ν^2+1) = 1 := ExpBound.weightEq e rfl
  have l : 976/1000 ≤ w := by
    apply le_of_mul_le_mul_right _ (show 0 < ν^2+1 by positivity)
    rw [we]
    nlinarith only [pow_le_pow_left₀ hn.le high 2]
  have h : w ≤ 981/1000 := by
    apply le_of_mul_le_mul_right _ (show 0 < ν^2+1 by positivity)
    rw [we]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 14/100) low 2]
  intro i
  have root : q₃ w (d.x i) = 0 :=
    isolate3 d.asLaw d.cardSites (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (orth3 (pow_pos hn 2) e rfl)
  constructor
  · by_contra! bad
    have r := lower3 (sub_nonneg.mpr l) (sub_nonneg.mpr bad)
    rw [show 976/1000+(w-976/1000)=w by ring,sub_sub_cancel,root,neg_zero] at r
    exact lt_irrefl _ r
  · by_contra! bad
    have r := upper3 (sub_nonneg.mpr h) (by linarith) (sub_nonneg.mpr bad)
    rw [sub_sub_cancel, show 7370/1000 + (d.x i-7370/1000) = d.x i by ring, root] at r
    exact lt_irrefl _ r

theorem span3 (d : Layout 3) {ν : ℝ}
    (low : 14/100 ≤ ν) (high : ν ≤ 31/200)
    (he : d.time 1 = 1/ν^2) (flat : d.Flat 3) (i j : Fin 3) :
    d.x i / d.x j < 41/5 := by
  rw [div_lt_iff₀ (d.pos j)]
  linarith only [(d.window3 low high he flat i).2, (d.window3 low high he flat j).1]

#print axioms span2
#print axioms span3
end BrownianSpan.Layout
