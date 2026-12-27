import CoreTailComplete
import CoreIntegralGlobal

/-!
The comparison which excludes a balanced pair. This is the main entry
point for the new part of the proof. The prerequisites in the manuscript
lead to precisely the two contact orders, the span comparison and stationarity.
-/
noncomputable section
open Polynomial
namespace BrownianSpan.Layout

variable {m : ℕ} {d : Layout m} {a B s c b : ℝ} {P : ℝ[X]}

/-- A competing pair of contacts has a unique endpoint test and
the weighted mean of its dilation derivative has an explicit positive sign. -/
theorem Pair.strictComparison (pair : d.Pair s c (m-1)) (hs : s < 1)
    (ends : d.Edges a B) (best : BeatsFlat m a B) :
    (∃! z : ℝ × ℝ[X], d.Interpolates a B s z.1 z.2) ∧
      ∀ b P, d.Interpolates a B s b P →
        0 < a^3/(6*(d.meanSite-a/2)) ∧
        a^3/(6*(d.meanSite-a/2)) ≤ c * d.variation s b P := by
  obtain ⟨b,P,p⟩ := ends.testExists hs
  refine ⟨⟨(b,P),p,?_⟩,fun _ _ q => pair.globalObstruction hs ends
    (best.cap ends.size ends.pos) q⟩
  intro z hz
  have v := ends.testUnique hs hz p
  exact Prod.ext v.1 v.2

/-- Every balanced pair is worse in span than some flat layout
of the same size. The comparison layout has a unique global optimum. -/
theorem Pair.worseThanFlat (pair : d.Pair s c (m-1)) (hs : s < 1)
    (ends : d.Edges a B) (fit : d.Interpolates a B s b P)
    (balance : d.variation s b P = 0) :
    ∃ r : Layout m, r.Flat m ∧
      (∀ q : ℝ, 0 < q → q ≠ 1 → r.time 1 < r.time q) ∧
      (∀ i j, r.x i/r.x j < B/a) := by
  by_contra! bad
  have best : BeatsFlat m a B := by
    intro r hr opt
    exact bad r hr opt
  obtain ⟨p,h⟩ := (pair.strictComparison hs ends best).2 b P fit
  rw [balance,mul_zero] at h
  exact p.not_ge h

/-- The qualitative endpoint conclusion stated only in terms of minimizers. -/
theorem excludeBalancedPair (ends : d.Edges a B) (hs : s < 1)
    (slow : d.Minimizer s) (fast : d.Minimizer 1) (flat : d.Flat (m-1))
    (best : BeatsFlat m a B) :
    ∃! z : ℝ × ℝ[X], d.Interpolates a B s z.1 z.2 ∧
      0 < d.variation s z.1 z.2 :=
  obstructMinimizers ends (best.cap ends.size ends.pos) hs slow fast flat

#print axioms Pair.strictComparison
#print axioms Pair.worseThanFlat
#print axioms excludeBalancedPair
end BrownianSpan.Layout
