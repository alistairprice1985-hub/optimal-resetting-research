import BackdropPool
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)
variable {μ ω : Nat → R} {F G : Triple R}
theorem baseCost (h : Pool μ ω s K U) (l : 0≤s) (j : Mid F s x e y)
    (n : Nat) : Moments.partialSum (charge μ ω s x e y) n ≤ (op F (prod F (poles μ ω)) (real s)).re := by
  apply partials _ ((pieces h.base F).eq ?_)
  · intro i
    have := sq_nonneg (a:=e-x*(μ i+s)⁻¹)
    have := mul_nonneg j.a j.c
    exact mul_nonneg (h.mid i) (by grind)
  intro i
  unfold mixed Pole.cubeTerms Pole.squareTerms Pole.terms Pole.residues charge Pole.freq
  rw [show real (μ i)+real s=real (μ i+s) by apply Bridge.ext <;> simp <;> grind]
  exact atCenter (by have := h.pos i; grind) _ j.val j.grad j.dd (ω i)

theorem baseBound (h : Pool μ ω s K U) (l : 0≤s) (j : Mid F s x e y)
    (k : Mid G s a b c) (i : op F (full F G μ ω) (real s)=real z)
    (n : Nat) : x*c+2*e*b+Moments.partialSum (charge μ ω s x e y) n ≤ z := by
  have v := baseCost h l j n
  rw [separate] at i
  have w := congrArg C.re i
  unfold op at w v
  simp only [addRe,mulRe,mulIm,j.val,j.grad,k.grad,k.dd,realRe,realIm] at w v
  grind

theorem baseNN (h : Pool μ ω s K U) (l : 0≤s) (j : Mid F s x e y)
    (k : Mid G s a b c) (i : op F (full F G μ ω) (real s)=real z) : 0≤z := by
  have := mul_nonneg j.a k.c
  have := mul_nonneg j.b k.b
  have e := baseBound h l j k i 0
  rw [Moments.partialSum] at e; grind
#print axioms baseBound
end Backdrop
end Prism
