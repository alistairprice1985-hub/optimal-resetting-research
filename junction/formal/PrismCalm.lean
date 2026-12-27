import PrismCombine
import PrismSplit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : Bridge.C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → Bridge.C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {s' g' h' l' x' y' : Map R}
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

open Witness
def Calm (K a Z B : R) (S₀ M₀ : Table R) :=
  ∃ f : Map R, (∀ x,0<x → f (real x)=real (operator (Witness.segment K S₀) M₀ x)) ∧
    0≤operator (Witness.segment K S₀) M₀ (a^2) ∧
    (∀ z,Slit z → ∀ n,Germ n f z) ∧
    (∀ z,mag z≤13*a^2 → (∀ n,Germ n f z) ∧
      mag (f z)≤B*operator (Witness.segment K S₀) M₀ (a^2)) ∧
    (∀ z : Bridge.C R,a≤4*z.re → mag z≤2*Z →
      mag (f (z*z))≤B*(1+mag z)^100*operator (Witness.segment K S₀) M₀ (a^2))


variable (t₀ : Tables K c T T₁ T₂ P U V S₀ M₀ U₀ Y₀)
include t₀

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Tables.blend (hc : CompleteUnit R) (hk : 1≤K)
    (j : ∀ x,0<x → f₀ (real x)=real (operator (Witness.segment K S₀) M₀ x))
    (g : ∀ x,0<x → f₁ (real x)=real (operator (Witness.segment K S₀)
      (Moments.convolution U₀ Y₀) x)) (β : R) (i : 0<x) :
    Prism.blend β c f₀ f₁ (real x)=real (Witness.signal K β S₀ m 0 x) := by
  rw [Prism.blend,j _ i,g _ i]
  have h := restLaw K (β*c) β S₀ m U₀ Y₀ x
  rw [t₀.rest hc hk p₀ β i] at h
  unfold operator side Witness.mult at h
  unfold operator
  apply Bridge.ext <;> simp <;> grind

theorem Tables.broad (hc : CompleteUnit R) (hk : 1≤K)
    (j : ∀ x,0<x → f₀ (real x)=real (operator (Witness.segment K S₀) M₀ x))
    (g : ∀ z,mag z≤13*s → (∀ n,Germ n f₀ z) ∧
      mag (f₀ z)≤B*operator (Witness.segment K S₀) M₀ s)
    (y : 0<β) (q : β*operator (Witness.segment K S₀) M₀ s≤1) (b₀ : 0≤B) (n : Nat) :
    WideBound (Witness.rest K (β*c) β S₀ m U₀ Y₀) s B n := by
  refine ⟨fun z => real β*f₀ z,⟨fun z h => (Germ.const _).mul ((g z h).1 _)⟩,?_,?_⟩
  · intro x hx
    dsimp only
    rw [t₀.rest hc hk p₀ β hx,j x hx]
    simp <;> grind
  intro z hz
  exact scaledMag (g z hz).2 y q b₀

#print axioms Tables.broad

end Prism
