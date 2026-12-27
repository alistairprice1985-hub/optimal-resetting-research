import PrismTables
import PrismSeed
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

open Bridge Witness Moments
variable {S₀ A₀ B₀ M₀ X₀ Y₀ U₀ : Table R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable [Euclidean R]
variable (t₀ : Tables K c T T₁ T₂ P U V S₀ M₀ U₀ Y₀)
include t₀

theorem Tables.axis (hk : 1≤K) (hx : 0<x) :
    Witness.segment K S₀ 0 x=(T (K⁻¹*x)).S.v := by
  rw [Witness.segment,resize,Semiring.pow_zero,Semiring.one_mul,Semiring.one_mul]
  exact t₀.path0 _ (mul_pos (inverseScale hk).1 hx)

theorem Tables.split (hc : CompleteUnit R) (hk : 1≤K)
    (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (ht : 0<t) :
    Witness.normalized K m 0 t-M₀ 0 t=side c U₀ Y₀ 0 t := by
  have h := p₀.solution.1.lengths.2.1
  rw [Witness.normalized,resize,Semiring.pow_zero,p₀.formula hc (mul_pos (inverseScale hk).1 ht),
    sideZero,t₀.center0 _ ht,t₀.turn0 _ ht,t₀.arm0 _ ht]
  simp only [middle,sideFactor,High.via,High.both,YLow.times]
  rw [show ∀ x z y : R,x*(c⁻¹*z)*(c*y)=(c*c⁻¹)*(x*z*y) by intros; grind,
    Field.mul_inv_cancel (by grind)]
  grind

theorem Tables.rest (hc : CompleteUnit R) (hk : 1≤K)
    (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (β : R) (ht : 0<t) :
    Witness.rest K (β*c) β S₀ m U₀ Y₀ 0 t=β*operator (Witness.segment K S₀) M₀ t := by
  have u := diffLadder (normalizeLadder hk (p₀.solution.2 2)) (t₀.center 2)
  have v := sideLadder c (t₀.turn 2) (t₀.arm 2)
  have w := u.unique v (fun _ => t₀.split hc hk p₀)
  have i := w 1 (by omega) t ht
  have j := w 2 (by omega) t ht
  rw [Witness.rest,Witness.signal,Witness.mult,opValue,opValue]
  unfold operator
  simp only [side,Witness.mult] at i j ⊢
  grind

#print axioms Tables.rest

end Prism
