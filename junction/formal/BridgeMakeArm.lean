import BridgeRealTerms
import BridgeShiftSum
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {u q U V : C R} {f g : Nat → C R}

namespace Pole
variable {μ w : Nat → R} {j : YLow.Jet R}
theorem makeTails (hc : CompleteUnit R) (p : 0≤r) (a : High.Mixture r μ (freq μ w r) j)
    (m : ∀ i k, i≤k → μ i≤μ k) (esc : ∀ b, ∃ i, b<μ i) (n : Nat) :
    Tails (arm μ w r j) r n (tail μ (residues w)) := by
  have b := baseRegular hc p a m
  have good : ∀ u, Slit u → Regular μ (residues w) u := by
    intro u su
    obtain ⟨_,h⟩ := gapAway a.pole m esc (gapSlit a.pole su)
    exact b.transfer h
  refine ⟨?_,⟨_,fun u su => (good u su).analytic n⟩,?_,?_⟩
  · simp only [tail,Nat.zero_add,arm]
  · intro i z sz
    exact ((good z sz).recurrence i).trans (residueEq a.pole p w i)
  intro i t pt h
  exact ⟨_,fun z l => ((b.drop i).transfer (gapRound (μ:=μ) h pt l)).analytic n⟩

#print axioms makeTails
end Pole

end Bridge
