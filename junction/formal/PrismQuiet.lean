import PrismSwitch
import PrismSupply
import PrismThin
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

variable (w₃ : Panel w₁ w₂ K b c d e T T₁ T₂ U V s' g' h' l' x' y')
include w₃

variable (t₀ : Tables K c T T₁ T₂ P U V S₀ M₀ U₀ Y₀)
include t₀

variable (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include p₀

theorem Panel.tame (hc : CompleteUnit R) (hk : 1≤K)
    (cut : 1024000*a^2=1) (q : Split K a Z B U (Witness.segment K S₀) M₀ D₀)
    (l : 2^tinyOrder N*c≤1) (u : 0<β)
    (i : β*operator (Witness.segment K S₀) M₀ (a^2)≤1)
    (j : 1≤2*(β*c)*(1+2^8192)) :
    Tame (scaled (a^2) 1 (Witness.segment K S₀)) (N+1) ∧
    Tame (scaled (a^2) 1 U₀) N := by
  have hs : 0<a^2 := by grind
  have e := thinBudget p₀.solution.1.lengths.2.1 l u q.nn i j
  obtain ⟨C₀,r,p⟩ := w₃.fastClose t₀ p₀ hc hk cut q N
  have k : Small (scaled (a^2) 1 D₀) N (4^N*operator (Witness.segment K S₀) M₀ (a^2)) := by
    intro n hn
    obtain ⟨z,h⟩ := q.slow n
    have t := Count.product (High.pow_nn (by grind : (0:R)≤4) n)
      (mul_nonneg (High.pow_nn (le_of_lt hs) n) z)
      (High.pow_mono (by grind : (1:R)≤4) hn) h
    unfold Witness.scaled
    rw [Semiring.one_mul,Moments.pow_mul_base,Semiring.mul_assoc]
    exact Abs.ofNonneg (mul_nonneg (High.pow_nn (by grind) _)
      (mul_nonneg (High.pow_nn (le_of_lt hs) _) z)) t
  have f := Prism.smallProduct r k
  rw [scaledProduct,Semiring.one_mul] at f
  refine ⟨tameOne hc hs ?_,Prism.tame hc hs p ?_ e⟩
  · apply (shapeEntire w₃.path.hol).close hc hs (segmentLadder hk (t₀.path _))
    · intro x h
      rw [w₃.spine t₀ hk h]; rfl
    intro z h
    have := w₃.path.one (by grind) cut h
    grind
  intro n hn
  exact (f n hn).rewrite (by unfold Witness.scaled clean; grind) rfl

#print axioms Panel.tame

end Prism
