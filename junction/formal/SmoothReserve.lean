import Lens
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

variable {S T A₀ H₁ H₂ : Map R} {w₁ w₂ : R → R} {L₁ L₂ : R}
  {P₀ T₀ V₀ W₀ : R → YLow.Jet R}

def reserve (n : Nat) : R := 98*((2:R)^(120*n))⁻¹

theorem reserveBound (n : Nat) (i : 0<n) :
    16*((2:R)^(120*n))⁻¹≤1 ∧ reserve (R:=R) n≤1 ∧ 256*reserve n*((2:R)^(100*n))≤1 := by
  have y : (1:R)≤2^(100*n) := by
    have := High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le (100*n))
    rw [Semiring.pow_zero] at this;exact this
  have z := High.pow_mono (show (1:R)≤2 by grind) (show 100*n+15≤120*n by omega)
  rw [Semiring.pow_add,show (2:R)^15=32768 by grind] at z
  have a : 0<(2:R)^(120*n) := by grind
  have t := mul_le_mul_of_nonneg_right z (le_of_lt (inv_pos_iff.mpr a))
  rw [Field.mul_inv_cancel (show (2:R)^(120*n)≠0 by grind)] at t
  have := mul_le_mul_of_nonneg_right y (le_of_lt (inv_pos_iff.mpr a))
  have := inv_pos_iff.mpr a
  unfold reserve
  grind
#print axioms reserveBound

theorem Output.preserved (v : Output B d b c (reserve n) p m T₀ V₀ W₀ f g S)
    (i : 0<n) : Result B d b c p m n T₀ V₀ W₀ f g S := by
  refine ⟨fun _ h => (v.1 _ h).1,?_,?_⟩
  · intro u h
    exact le_trans (mul_le_mul_of_nonneg_right (v.1 u h).2
      (High.pow_nn (show (0:R)≤2 by grind) _)) (reserveBound n i).2.2
  intro y x r j k l a
  obtain ⟨o,e⟩ := v.2 y x r j k l a
  rw [bottomReal] at o e
  rw [idealReal,changeReal] at e
  exact divideReal o e
#print axioms Output.preserved
end Optical.Lens

