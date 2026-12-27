import PrismPlane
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



/-- Remove the constant Taylor coefficient before bounding the modulus.
This keeps the lower frequency estimate independent of the route mass. -/
def residual (P : R → Jet R) (t : R) : Jet R :=
  {P t with v := (P t).v-(P 0).v}

theorem removeBase (hc : CompleteUnit R)
    (p : Short.Taylor.Entire α) (u : Realizes α P) :
    ∃ f, Continuation (residual P) f := by
  obtain ⟨Q,q⟩ := p.offset.realize hc
  have v := lift hc p.offset q
  have j (t : R) (ht : 0≤t) : (residual P t).v=t*(Q t).v := by
    have m := transferOffset p u.val q.val ht
    have y := u.val.zero p
    change (P t).v-(P 0).v=_
    grind
  refine ⟨fun z => z*extension hc p.offset z,Bridge.Entire.id.mul v.entire,?_,?_,?_,?_⟩
  · intro t ht
    rw [v.agree _ ht,j _ ht]
    apply Bridge.ext <;> simp <;> grind
  · intro z
    rw [j _ (magNN _),magMul]
    exact mul_le_mul_of_nonneg_left (v.bound _) (magNN _)
  · intro s t l i
    rw [j _ l,j _ (le_trans l i)]
    exact YLow.product l (v.nn _ l) i (v.mono s t l i)
  intro t i
  rw [j _ i]
  exact mul_nonneg i (v.nn _ i)

theorem Physical.fixedBasal (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) : (P 0).v=I (I w₀) 1 ∧ ∃ p, Continuation (residual P) p := by
  obtain ⟨_,_,q⟩ := regPair hc p₀.path.length p₀.path.density
  have h := (q.cos.entire (endpoint p₀.path.length)).offset
  have a := p₀.offset hc p₀.path.density
  refine ⟨?_,removeBase hc h a⟩
  rw [a.val.zero h]
  change I (I (wt w₀ (mono 0))) 1=I (I w₀) 1
  have l : wt w₀ (mono 0)=w₀ := by
    funext x
    unfold wt mono
    rw [Semiring.pow_zero]
    grind
  rw [l]

#print axioms Physical.fixedBasal

end Prism
