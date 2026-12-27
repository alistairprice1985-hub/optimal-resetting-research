import BoundaryFamily
import BoundaryJets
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

open Short.Vol Short.RI
namespace Boundary
open Bern Brouwer
variable {w v : R → R}

/-- A family of admissible profiles. It can approximate a parameterized
    family of speeds uniformly in primitive while retaining continuity. -/
structure Design (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] where
  accepts : (R → R) → Prop
  approximate : ∀ {X K e : R}, CompleteUnit R → 0<X → 0<K → 0<e →
    ∀ {m : Nat} {A : (Nat → R) → Prop} {W : (Nat → R) → R → R},
      (∀ u, A u → Segment (W u) X K) →
      (∀ x, Inside X x → Scalar m A (fun u => I (W u) x)) →
      ∃ V : (Nat → R) → R → R,
       UniformOn m A X (fun p=>I (V p)) ∧
       ∀ u, A u → Segment (V u) X K ∧ accepts (V u) ∧ nearWeight X e (W u) (V u)

def jets (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (k : Nat) : Design R where
  accepts w := Polynomial w ∧ Matched k w
  approximate := by
    intro X K e hc hx hk he m A W p s
    letI : Euclidean R:=Classical.choice (metric hc)
    obtain ⟨n,t⟩:=approx hc hx hk he k
    exact ⟨_,varying hx p s n k,fun u a=>⟨paintSegment (p u a) k n,
      ⟨paintPoly k n X (W u),paintMatched hx (W u) k n⟩,t _ (p u a)⟩⟩

#print axioms jets
end Boundary

end Optical.Taper
