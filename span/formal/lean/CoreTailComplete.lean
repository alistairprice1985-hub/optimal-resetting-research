import CoreFloors

/-! Explicit span bounds for every flat law of size two or three, and
the CDF conclusion for competitors with no auxiliary frequency data. -/
noncomputable section
open Real ResetSpanCheck
namespace BrownianSpan

theorem twoSpan (d : Layout 2) (hd : d.Flat 2) (i j : Fin 2) :
    d.x i / d.x j < 37/10 := by
  obtain ⟨ν,np,e⟩ := Layout.frequency d.timePositive
  have van := d.flatMiss np e.symm (by decide : 0 < 2) hd
  exact d.span2 (floorTwo d ν np e.symm hd)
    (d.asLaw.freqTwo np van (by decide)).le e.symm hd i j

theorem threeSpan (d : Layout 3) (hd : d.Flat 3) (i j : Fin 3) :
    d.x i / d.x j < 41/5 := by
  obtain ⟨ν,np,e⟩ := Layout.frequency d.timePositive
  have van := d.flatMiss np e.symm (by decide : 0 < 3) hd
  exact d.span3 (floorThree d ν np e.symm hd)
    (d.asLaw.freqThree np van (by decide)).le e.symm hd i j

variable {n m : ℕ} {a B : ℝ}

/-- Section 7. All scales follow from the upper comparison and a fast
global minimizer with at least 2m−2 vanishing conditions. -/
theorem Layout.completeCDF (d : Layout n) (hm : 2 ≤ m) (ap : 0 < a)
    (lo : ∀ i, a ≤ d.x i) (top : ∀ i, d.x i ≤ B)
    (best : BeatsFlat m a B) (flat : d.Flat (m-1))
    (opt : ∀ q : ℝ, 0 < q → d.time 1 ≤ d.time q) :
    ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2) :=
  d.distributionBound hm ap lo top (best.cap hm ap) flat opt

#print axioms twoSpan
#print axioms threeSpan
#print axioms Layout.completeCDF
end BrownianSpan
