import CoreTailFrequency

/-!
Numerical scale estimates are now expressed in terms of the physical
flat contact and the classical span bound. The only extra frequency
information required is the sharpened cap for 4 and 5.
-/
noncomputable section
open Real ResetSpanCheck ResetSpanCheck.CoreTail
namespace BrownianSpan.Layout
open ScaleProof

variable {n m : ℕ} (d : Layout n) {ν a B : ℝ}

theorem estimatedRows (e : Endpoints m) (hm : 4 ≤ m) (ap : 0 < a)
    (lo : ∀ i, a ≤ d.x i) (span : B/a ≤ e.b/floorNode e)
    (np : 0 < ν) (he : d.time 1 = 1/ν^2) (flat : d.Flat (m-1))
    (four : m = 4 → ν ≤ 155/1000) (five : m = 5 → ν ≤ 125/1000) :
    ∃ k, exp 1 * ν / 2 ≤ k ∧ Rows (k*B) (k*a) := by
  obtain ⟨η,p,sm⟩ := d.lowFirst (by omega : 3 ≤ m-1) flat lo
  have freq := (d.cappedFrequency (by omega : 2 ≤ m-1) np he flat).le
  refine ⟨34/25*ν,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right expScale np]
  · rcases le_or_gt m 10 with h|h
    · apply finiteRows e hm h p ap np sm span
      unfold FrequencyCap
      split
      · apply four; assumption
      split
      · apply five; assumption
      exact freq
    · exact largeRows e (by omega) p ap np sm span freq

/-- Complete CDF implication for contacts of order at least 2m-2. -/
theorem estimatedCDF (e : Endpoints m) (hm : 4 ≤ m) (ap : 0 < a)
    (lo : ∀ i, a ≤ d.x i) (top : ∀ i, d.x i ≤ B)
    (span : B/a ≤ e.b/floorNode e)
    (np : 0 < ν) (he : d.time 1 = 1/ν^2) (flat : d.Flat (m-1))
    (opt : ∀ q : ℝ, 0 < q → d.time 1 ≤ d.time q)
    (four : m = 4 → ν ≤ 155/1000) (five : m = 5 → ν ≤ 125/1000) :
    ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2) := by
  obtain ⟨k,hk,r⟩ := d.estimatedRows e hm ap lo span np he flat four five
  rw [he] at opt
  exact d.tailCDF ap top (.inr ⟨ν,k,np,d.globalBound np opt,hk,r⟩)

#print axioms estimatedRows
#print axioms estimatedCDF
end BrownianSpan.Layout
