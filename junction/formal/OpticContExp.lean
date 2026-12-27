import OpticCart
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Brouwer
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
variable {F : (Nat → R) → Stage R} {m : Nat}
variable {a b : (Nat → R) → R} {f g : (Nat → R) → C R}
variable {E : R → R}
theorem expScalar (p : Switch.BM.Exponential E) (h : Scalar n A a) :
    Scalar n A (fun X => E (a X)) := by
  intro X i ε e
  let M := E (a X+1)
  have b : 0<M := p.pos _
  obtain ⟨t,tp,te⟩ := Short.RI.splitTol e b
  have ex : ∃ r:R,0<r ∧ r≤t ∧ r≤1 := by
    by_cases q : t≤1
    · exact ⟨t,tp,le_refl _,q⟩
    exact ⟨1,zero_lt_one,by grind,le_refl _⟩
  obtain ⟨r,rp,l,k⟩ := ex
  obtain ⟨d,dp,f⟩ := h X i r rp
  refine ⟨d,dp,?_⟩
  intro Y j v
  have u := f Y j v
  have g : E (a Y)≤M := p.mono (by grind)
  have q : E (a X)≤M := p.mono (by grind)
  have plus (x y : R) (z : E x≤M) (w : x-y≤t) : E x-E y≤ε := by
    have z1 := mul_le_mul_of_nonneg_left (p.lower (y-x)) (le_of_lt (p.pos x))
    rw [←p.add,show x+(y-x)=y by grind] at z1
    have := mul_le_mul_of_nonneg_left w (le_of_lt (p.pos x))
    have := mul_le_mul_of_nonneg_right z (le_of_lt tp)
    grind
  have := plus _ _ g (show a Y-a X≤t by grind)
  exact ⟨by grind,plus _ _ q (by grind)⟩
#print axioms expScalar
end Optical
