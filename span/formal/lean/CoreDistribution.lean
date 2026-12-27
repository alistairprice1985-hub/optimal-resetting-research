import CoreSmall
import CoreTailScale

/-! Distribution control at a fast contact. The small-degree frequency
estimates are theorems for every finite law. No numerical oracle is used. -/
noncomputable section
open Real ResetSpanCheck ResetSpanCheck.CoreTail
namespace BrownianSpan
open ScaleProof

/-- Explicit span caps for a putative minimum, in each size range. -/
def SpanCap (m : ℕ) (a B : ℝ) : Prop :=
  (m = 2 → 10*B ≤ 37*a) ∧
  (m = 3 → B ≤ 41/5*a) ∧
  (4 ≤ m → ∃ e : Endpoints m, B/a ≤ e.b/floorNode e)

namespace Layout

variable {n m : ℕ} (d : Layout n) {a B ν : ℝ}

theorem distributionBound (hm : 2 ≤ m) (ap : 0 < a)
    (lo : ∀ i, a ≤ d.x i) (top : ∀ i, d.x i ≤ B)
    (cap : SpanCap m a B) (flat : d.Flat (m-1))
    (opt : ∀ q : ℝ, 0 < q → d.time 1 ≤ d.time q) :
    ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2) := by
  let ν := Real.sqrt (1/d.time 1)
  have np : 0 < ν := sqrt_pos.mpr (one_div_pos.mpr d.timePositive)
  have he : d.time 1 = 1/ν^2 := by
    rw [show ν^2 = 1/d.time 1 from Real.sq_sqrt (one_div_pos.mpr d.timePositive).le,
      one_div_one_div]
  have van := d.flatMiss np he (by omega : 0 < m-1) flat
  by_cases two : m = 2
  · exact d.tailCDF ap top (.inl (cap.1 two))
  by_cases three : m = 3
  · have g := d.asLaw.freqTwo np van (by omega)
    have mv : Van (miss (ν^2) (F d.tailSites d.weights)) 1 3 := by
      intro j hj
      exact van j (by omega)
    obtain ⟨k,hk,rows⟩ := d.asLaw.thirdRows np g mv ap
      (d.atSites (Q:=fun y => a ≤ y) lo) (cap.2.1 three)
    rw [he] at opt
    exact d.tailCDF ap top (.inr ⟨ν,k,np,d.globalBound np opt,hk,rows⟩)
  obtain ⟨e,span⟩ := cap.2.2 (by omega)
  apply d.estimatedCDF e (by omega) ap lo top span np he flat opt
  · intro h
    linarith only [d.asLaw.freqThree np van (by omega)]
  · intro h
    linarith only [d.asLaw.freqFour np van (by omega)]

#print axioms distributionBound
end Layout
end BrownianSpan
