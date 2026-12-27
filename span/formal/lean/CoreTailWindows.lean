import CoreTailMore
import CoreTailSigns
import CoreTailIsolate
import CoreSmall

/-! Coarse node windows without a lower frequency input, and refined
span estimates assuming only an upper bound on 1 - F(1). -/
noncomputable section
open Finset Real
namespace ResetSpanCheck.TinyRule
variable {s : Finset ℝ} {p : ℝ → ℝ} {ν w : ℝ}

theorem enclosure2 (u : Law s p) (card : s.card = 2) (np : 0 < ν)
    (e : Van (miss (ν^2) (F s p)) 1 3) (hw : w = 1-F s p 1) :
    ∀ x ∈ s, 1180/1000 < x ∧ x < 4740/1000 ∧
      (w ≤ 9550/10000 → x < 4360/1000) := by
  have high := u.freqTwo np e (by decide)
  have we := ExpBound.weightEq e hw
  have l : 947/1000 ≤ w := by
    apply le_of_mul_le_mul_right _ (show 0 < ν^2+1 by positivity)
    rw [we]
    nlinarith only [pow_le_pow_left₀ np.le high.le 2]
  have h : w ≤ 10000/10000 := by rw [hw]; linarith [u.positiveF 1]
  intro x hx
  have root : q₂ w x = 0 := isolate2 u card hx (orth2 (pow_pos np 2) e hw)
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    have r := lower2 (sub_nonneg.mpr l) (sub_nonneg.mpr bad)
    rw [show 947/1000+(w-947/1000)=w by ring,sub_sub_cancel,root] at r
    exact lt_irrefl _ r
  · by_contra! bad
    have r := broad2 (sub_nonneg.mpr h) (by linarith) (sub_nonneg.mpr bad)
    rw [sub_sub_cancel,show 4740/1000+(x-4740/1000)=x by ring,root] at r
    exact lt_irrefl _ r
  · intro small
    by_contra! bad
    have r := final2 (sub_nonneg.mpr small) (by linarith) (sub_nonneg.mpr bad)
    rw [sub_sub_cancel,show 4360/1000+(x-4360/1000)=x by ring,root] at r
    exact lt_irrefl _ r

theorem refined2 (u : Law s p) (card : s.card = 2) (np : 0 < ν)
    (e : Van (miss (ν^2) (F s p)) 1 3) (small : 1-F s p 1 ≤ 9550/10000)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : x/y < 37/10 := by
  have m := enclosure2 u card np e rfl
  rw [div_lt_iff₀ (u.positive y hy)]
  linarith only [(m x hx).2.2 small,(m y hy).1]

theorem enclosure3 (u : Law s p) (card : s.card = 3) (np : 0 < ν)
    (e : Van (miss (ν^2) (F s p)) 1 5) (hw : w = 1-F s p 1) :
    ∀ x ∈ s, 900/1000 < x ∧ x < 7760/1000 ∧
      (w ≤ 9815/10000 → x < 7370/1000) := by
  have high := u.freqThree np e (by decide)
  have we := ExpBound.weightEq e hw
  have l : 976/1000 ≤ w := by
    apply le_of_mul_le_mul_right _ (show 0 < ν^2+1 by positivity)
    rw [we]
    nlinarith only [pow_le_pow_left₀ np.le high.le 2]
  have h : w ≤ 10000/10000 := by rw [hw]; linarith [u.positiveF 1]
  intro x hx
  have root : q₃ w x = 0 := isolate3 u card hx (orth3 (pow_pos np 2) e hw)
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    have r := lower3 (sub_nonneg.mpr l) (sub_nonneg.mpr bad)
    rw [show 976/1000+(w-976/1000)=w by ring,sub_sub_cancel,root,neg_zero] at r
    exact lt_irrefl _ r
  · by_contra! bad
    have r := broad3 (sub_nonneg.mpr h) (by linarith) (sub_nonneg.mpr bad)
    rw [sub_sub_cancel,show 7760/1000+(x-7760/1000)=x by ring,root] at r
    exact lt_irrefl _ r
  · intro small
    by_contra! bad
    have r := final3 (sub_nonneg.mpr small) (by linarith) (sub_nonneg.mpr bad)
    rw [sub_sub_cancel,show 7370/1000+(x-7370/1000)=x by ring,root] at r
    exact lt_irrefl _ r

theorem refined3 (u : Law s p) (card : s.card = 3) (np : 0 < ν)
    (e : Van (miss (ν^2) (F s p)) 1 5) (small : 1-F s p 1 ≤ 9815/10000)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : x/y < 41/5 := by
  have m := enclosure3 u card np e rfl
  rw [div_lt_iff₀ (u.positive y hy)]
  linarith only [(m x hx).2.2 small,(m y hy).1]

#print axioms refined2
#print axioms refined3
end ResetSpanCheck.TinyRule
