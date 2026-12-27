import CoreTailCDF
import CoreQuintic

noncomputable section
open Real
namespace ResetSpanCheck.CoreTail
variable {s : Finset ℝ} {p : ℝ → ℝ} {a B ν k : ℝ}

def Rows (b c : ℝ) : Prop :=
  (b ≤ 63/20 ∧ c = 48/125) ∨ (b ≤ 4 ∧ c ≤ 11/50) ∨ (b ≤ 109/25 ∧ c ≤ 3/25)

/-- Section 7. The three scale alternatives imply the required CDF bound. -/
theorem rowsCDF (u : Law s p) (ap : 0 < a) (top : ∀ i ∈ s, i ≤ B)
    (np : 0 < ν) (optimal : ∀ q : ℝ, 0 < q → miss (ν^2) (F s p) q ≤ 0)
    (scale : exp 1 * ν / 2 ≤ k) (rows : Rows (k*B) (k*a)) : CDF s p a :=
  scaledCDF u ap top np optimal scale (fun _ _ => SpanScale.quintic rows)

/-- This version covers the small-span case directly, including m = 2. -/
theorem eitherCDF (u : Law s p) (ap : 0 < a) (top : ∀ i ∈ s, i ≤ B)
    (bounds : 10*B ≤ 37*a ∨ ∃ ν k : ℝ, 0 < ν ∧
      (∀ q : ℝ, 0 < q → miss (ν^2) (F s p) q ≤ 0) ∧
      exp 1 * ν / 2 ≤ k ∧ Rows (k*B) (k*a)) : CDF s p a := by
  rcases bounds with r | ⟨ν,k,np,h,sc,rows⟩
  · exact smallCDF u ap top r
  · exact rowsCDF u ap top np h sc rows

#print axioms eitherCDF
end ResetSpanCheck.CoreTail
