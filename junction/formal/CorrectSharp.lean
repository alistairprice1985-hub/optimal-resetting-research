import CorrectChain
import CorrectScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem regulatedSharp (hc : CompleteUnit R) (f : Nat → Tree R) (Δi : Nat→R) (Δ ξ : R)
    (xp : 0<ξ) (sq : ξ^2=2)
    (len : ∀ i, 9*(f i).K*(f i).L^2 =2+9*(f i).e*Δi i)
    (ec : Lim (fun i => (f i).e) 0) (lim : Lim Δi Δ) :
    0 ≤ Δ ∧ 16*ξ ≤ 3645*Δ^4 ∧ (Late (fun i => (f i).a=0) → 64*ξ ≤10935*Δ^4) := by
  obtain ⟨S,s⟩ := divide (show (0:R)<3 by grind) ξ
  obtain ⟨ℓ,l⟩ := divide (show (0:R)<4 by grind) ξ
  obtain ⟨α,j⟩ := divide (show (0:R)<12 by grind) 1
  have es : 9*S^2=2 := by rw [show 9*S^2=(3*S)^2 by grind,s,sq]
  have z (i : Nat) : (f i).scaled^2=S^2+(f i).e*Δi i := by
    have q := len i
    rw [show 9*(f i).K*(f i).L^2=9*((f i).K*(f i).L^2) by grind,(f i).dimension] at q
    grind
  let a : Study R := ⟨f, fun i => Classical.choice ((f i).view hc), Δi,Δ,ξ,S,ℓ,α,
    xp,sq,by grind,by grind,by grind,j,z,ec,lim,hc⟩
  exact ⟨lim.nn (fun i => le_of_lt ((f i).excess hc (len i))),a.sharp⟩
#print axioms regulatedSharp
end Correct
