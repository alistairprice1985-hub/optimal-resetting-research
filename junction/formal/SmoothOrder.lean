import SmoothAttain
import TaperCeil
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.PolynomialArms
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R} {qs : List R} {E₀ : R → R}

omit [Euclidean R] in
/-- Uniform, matching fourth-power bounds, including all absolute constants.
The upper bound covers every medium with the prescribed lengths. The lower
one constructs a constant path with polynomial speeds on each reflecting arm. -/
theorem order (hc : CompleteUnit R) (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) :
    ∃ u k, Index K L₁ L₂ u k ∧
      Ceil hc K L₁ L₂ (score K u k) ∧ Attain hc K L₁ L₂ u (score K u k) := by
  letI : Euclidean R := Classical.choice (metric hc)
  obtain ⟨u,k,a⟩:=indexExists hc kp l r
  exact ⟨u,k,a,ceiling hc kp a,achieve hc kp a⟩

omit [Euclidean R] in
theorem perIndex (hc : CompleteUnit R) (kp : 1≤K) (a : Index K L₁ L₂ u k) :
    Ceil hc K L₁ L₂ (score K u k) ∧ Attain hc K L₁ L₂ u (score K u k) := by
  letI : Euclidean R := Classical.choice (metric hc)
  exact ⟨ceiling hc kp a,achieve hc kp a⟩

#print axioms order
#print axioms perIndex
#print axioms select

end Optical.Taper.PolynomialArms
