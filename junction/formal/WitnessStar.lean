import WitnessCertified
import WitnessResolvent
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable {Ω : Type} {u v h : Ω → R} {C : Ω → Prop} {x : Ω} {μ : R}

/-- Common small neighborhood for two continuous forcing terms.
    J averages boundary values. I integrates the triangular kernel
    against speed, averaged over incident edges. The last identities
    are the twice integrated equations with outgoing slopes cancelled. -/
structure Star (C : Ω → Prop) (u v h : Ω → R) (x : Ω) (s μ : R) : Prop where
  data : ∀ ε, 0<ε → ∃ (U : Ω → Prop) (I J : (Ω → R) → R),
    (∀ y, U y → u x-s*v x-ε ≤ u y-s*v y ∧ μ*h y ≤ μ*h x+ε) ∧
    (∀ f g, (∀ y, U y → f y≤g y) → I f≤I g) ∧
    (∀ b, I (fun _ => b) = I (fun _ => 1)*b) ∧ 0<I (fun _ => 1) ∧
    (∀ f g, (∀ y, C y → f y≤g y) → J f≤J g) ∧
    (∀ b, J (fun _ => b) = b) ∧
    (∀ c, J (fun y => c*v y-h y)=c*J v-J h) ∧
    v x=J v+I (fun y => u y-s*v y) ∧ h x=J h+I (fun y => μ*h y)

theorem Star.cell (a : Star C u v h x s μ) : Cell C u v h x s μ := by
  constructor
  intro ε p
  obtain ⟨U,I,J,w,l,g,m,z,d,q,r,t⟩ := a.data ε p
  refine ⟨J,I (fun _ => 1),m,?_,?_,?_⟩
  · intro c b y
    have j := z (fun _ => b) (fun y => c*v y-h y) y
    rw [d,q] at j
    exact j
  · have j := l (fun _ => u x-s*v x-ε) (fun y => u y-s*v y) (fun y k => (w y k).1)
    rw [g] at j
    grind
  · have j := l (fun y => μ*h y) (fun _ => μ*h x+ε) (fun y k => (w y k).2)
    rw [g] at j
    grind

#print axioms Star.cell
#print axioms Resolvent.probe
#print axioms certified

end Witness
