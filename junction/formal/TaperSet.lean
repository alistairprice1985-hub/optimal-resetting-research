import JunctionLinkZero
import TaperTotal
import Place
import Harvest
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

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R} {qs : List R}
theorem exactSet (hp : 0<b)
    (q : ∃ y,y∈qs) (l : ∀ y,y∈qs → 0≤y)
    (s : ∀ r,0≤r → Floor b B f r (r∈qs)) :
    ∀ x, Global f x ↔ x∈qs := by
  intro x
  constructor
  · intro w
    obtain ⟨y,i⟩:=q
    have a:=(s y (l y i)).2.mpr i
    have h:=mul_le_mul_of_nonneg_left (w.2 y (l y i)) (le_of_lt hp)
    exact (s x w.1).2.mp (le_antisymm (s x w.1).1 (by rw [a];exact h))
  intro h
  have v:=l _ h
  have t:=(s x v).2.mpr h
  refine ⟨v,?_⟩
  intro y u
  apply (mul_le_mul_iff_of_pos_left hp).mp
  rw [←t]
  exact (s y u).1

#print axioms exactSet

end Optical.Taper
