import PrismReference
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
variable [Euclidean R] {δ : R} {p₁ s₁ v₁ w₃ : Map R}
variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

structure Sky (δ : R) (f : Map R) : Prop where
  germ : ∀ z j, Germ j f z
  axis : ∀ x, (f (real x)).im=0
  size : ∀ z,mag z≤288*δ → mag (f z)≤2^64*(f (real (32*δ))).re

def Formula (K : R) (m : Nat → R → R) (U V : R → Jet R) (p s v w : Map R) :=
  ∀ x,0<x → m 0 (K⁻¹*x)=(p (real x)).re+(s (real x)).re*(K⁻¹*(U (K⁻¹*x)).v)+
    ((v (real x)).re+x*(w (real x)).re*(K⁻¹*(U (K⁻¹*x)).v))*(K⁻¹*(V (K⁻¹*x)).v)

theorem Formula.swap (g : Formula K m U V p₁ s₁ v₁ w₃) : Formula K m V U p₁ v₁ s₁ w₃ := by
  intro x h
  rw [g x h]
  grind

end Prism
