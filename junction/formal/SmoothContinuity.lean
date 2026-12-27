import SmoothEnvelope
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI Correct.Barrier
open Lens
variable {w₀ w₁ : R → R} {P Q J T : R → Bridge.C R} {Z : Bridge.C R}
variable {U V : Map R} {ε : R}

variable {W : (Nat → R) → R → R} {A : (Nat → R) → Prop}

theorem responseContinuous (s : ∀ p, A p → Segment (W p) X K)
    (o : ∀ p, ∀ q : A p, Solver (s p q))
    (m : Bern.UniformOn n A X (fun p => I (W p)))
    {H : (Nat → R) → R → R}
    (y : ∀ p, ∀ q : A p, ∀ r, H p r=r*(o p q).model.rho r)
    (hr : 0≤r) : Brouwer.Scalar n A (fun p => H p r) := by
  intro p u e he
  obtain ⟨h,i,j⟩:=Lattice.shrink he (r*modulus r K X)
  obtain ⟨d,k,t⟩:=m p u h i
  refine ⟨d,k,?_⟩
  intro l a b
  dsimp only
  rw [y p u,y l a]
  have v:=realLimit (o p u) (o l a) hr (t l a b) (le_of_lt i)
  have :=normSides (r*(o p u).model.rho r-r*(o l a).model.rho r)
  have :=j _ i (le_refl _)
  grind (ematch := 0)
#print axioms responseContinuous

end Optical.Taper
