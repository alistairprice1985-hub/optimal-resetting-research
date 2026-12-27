import FixedEndRates
import BoundaryCutFamily
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}
variable {mode : Boundary.Design R} {G₀ : Join.Grid E₀ n z d s L ε}

/-- Realization of either normalized arm by a finite physical segment.
    The contrast conditions include the terminal comparison, the cost
    of the calibrated core, and the lower speed floor. -/
theorem endProduction (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [Euclidean R] : EndProduction R := by
  intro E₀ n z d s L ε κ ℓ B K e G hc a mode
  constructor
  · intro h
    obtain ⟨T,Δ,t,r,c⟩ := a.allocate h
    obtain ⟨F⟩ := End.plant hc a t r c
    obtain ⟨V⟩ := End.materialize hc F mode
    exact ⟨V.short⟩
  intro q j h
  obtain ⟨T,Δ,t,r,c⟩ := a.allocate (a.sufficient j h)
  obtain ⟨F⟩ := End.plant hc a t r c
  obtain ⟨V⟩ := End.materialize hc F mode
  exact ⟨V.long j (a.largeSupply h r)⟩

/-- A cutoff design leaves a unit-speed neighborhood of the attachment.
    Its width may depend on the chosen parameter. -/
theorem EndArm.collar {χ : R → R → R} (t : Boundary.Transition χ)
    (F₀ : EndArm G₀ κ ℓ B K e t.design) (hp : Deck (2*n) (64*z) p) :
    ∃ a : R, 0<a ∧ ∀ x, 2*x≤a → F₀.speed p x=1 := by
  obtain ⟨a,f,hp,_,hf⟩ := F₀.member p hp
  refine ⟨a,hp,?_⟩
  intro x i
  rw [hf]
  unfold Boundary.cut
  rw [t.zero _ hp x i]
  grind

#print axioms endProduction
#print axioms EndArm.collar
end Optical.Taper
