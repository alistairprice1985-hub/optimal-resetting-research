import PrismCalm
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

variable {J₀ G₀ D₀ F₀ C₀ Y₁ : Table R}
open Witness

def clean (S₀ M₀ D₀ : Table R) : Table R :=
  fun i x => M₀ i x-Moments.convolution S₀ D₀ i x

structure Split (K a Z B : R) (U : R → Jet R) (S₀ M₀ D₀ : Table R) : Prop where
  nn : 0≤operator S₀ M₀ (a^2)
  outer : ∃ f : Map R, (∀ x,0<x → f (real x)=real (operator S₀ M₀ x)) ∧
    (∀ z,Slit z → ∀ n,Germ n f z) ∧
    (∀ z : Bridge.C R,a≤4*z.re → mag z≤2*Z →
      mag (f (z*z))≤B*(1+mag z)^100*operator S₀ M₀ (a^2))
  ladder : ∀ n,Moments.Ladder D₀ n
  slow : ∀ i,0≤D₀ i (a^2) ∧ (a^2)^i*D₀ i (a^2)≤operator S₀ M₀ (a^2)
  fast : ∃ g : Map R, (∀ x,0<x → g (real x)=real (K⁻¹*(U (K⁻¹*x)).v-D₀ 0 x)) ∧
    (∀ z,mag z≤13*a^2 → (∀ n,Germ n g z) ∧ mag (g z)≤720)
  inner : ∃ h : Map R, (∀ x,0<x → h (real x)=real (operator S₀ (clean S₀ M₀ D₀) x)) ∧
    (∀ z,mag z≤13*a^2 → (∀ n,Germ n h z) ∧ mag (h z)≤B*operator S₀ M₀ (a^2))

end Prism
