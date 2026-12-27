import CoreLow2
import CoreLow3
import CoreTailLink
import CoreTailWindows

/-! Close the two remaining small span comparisons with no numerical inputs. -/
noncomputable section
open Real ResetSpanCheck ResetSpanCheck.TinyRule
namespace BrownianSpan

theorem floorTwo : FrequencyFloor 2 (23/100) := by
  intro d ν np he flat
  have e := d.flatMiss np he (by decide : 0 < 2) flat
  have h := enclosure2 d.asLaw d.cardSites np e rfl
  apply (lowerFreq2 d.asLaw d.cardSites _ np e).le
  intro x hx
  linarith only [(h x hx).2.1]

theorem floorThree : FrequencyFloor 3 (14/100) := by
  intro d ν np he flat
  have e := d.flatMiss np he (by decide : 0 < 3) flat
  have h := enclosure3 d.asLaw d.cardSites np e rfl
  apply (lowerFreq3 d.asLaw d.cardSites _ np e).le
  intro x hx
  linarith only [(h x hx).2.1]

theorem BeatsFlat.cap {m : ℕ} {a B : ℝ} (best : BeatsFlat m a B)
    (hm : 2 ≤ m) (ha : 0 < a) : SpanCap m a B :=
  spanCapOfFlat hm ha best (fun _ => floorTwo) (fun _ => floorThree)

#print axioms floorTwo
#print axioms floorThree
#print axioms BeatsFlat.cap
end BrownianSpan
