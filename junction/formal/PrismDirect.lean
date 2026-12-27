import PrismShell
import PrismSlit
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
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

open Witness

theorem primal (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (k : 1≤K) (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3)
    (eq : Z^2=K*r) (hz : 1≤Z) (v : 0<a) (cut : 32000*a^2=1)
    (ha : 12800≤A) (n N : Nat) :
    ∃ f : Map R, Envelope f Z a A 1 ((2^80)^28) n N 28 4480 ∧
      ∀ x,0<x → f (real x)=real (-(Witness.normalized K m 1 x)) := by
  have g : 0<K := by grind
  obtain ⟨p,s,v',w',x,y,b⟩ := mapExists p₀ hc g
  obtain ⟨f,h⟩ := b.regular (n+N+3)
  have h₁ := fun z l => (h z l).diff
  have q : a≤1 := sq_le zero_le_one (by grind)
  refine ⟨f,⟨⟨v,by grind,q⟩,⟨Moments.power_pos (by grind) _,zero_lt_one⟩,⟨?_,?_,?_⟩,
    fun z l => (h z l).regular.cut (by omega),
    (h _ (Or.inl (DiskProof.square v))).regular.cut (by omega),?_⟩,?_⟩
  · rw [Moments.pow_mul_exp,Moments.pow_mul_exp]
    rw [show (1:R)^2=1 by grind,Semiring.mul_one]
    exact le_refl _
  · grind
  · grind
  · intro z i l
    apply slitBound hc v cut hz h₁ _ i l
    intro t y₀ u B q₀ d
    rw [eq] at u
    exact b.shell p₀ hc g hr w j y₀ u q₀ d
  have l := scaledRestriction (K:=(1:R)) zero_lt_one h₁
    (normalizeLadder k (p₀.solution.2 1)) (fun t i => by
      rw [Semiring.one_mul]; exact b.realAxis p₀ hc g i)
  intro t i
  have z := l t i
  rw [Semiring.one_mul,show ∀ w : C R,real 1*w=w by intro u; apply Bridge.ext <;> simp <;> grind] at z
  exact z

#print axioms primal

end Prism
