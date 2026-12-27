import FixAnalytic
import FixContact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q : R → R} {S : R → Prop}
variable {F G : Map R} {o p : C R}


/-- Version with the specified dyadic disk budget. The analytic bound
need not have a nonzero margin. -/
theorem diskBookTiny (hc : CompleteUnit R) (d : 8*δ≤1)
    (h : ∀ z,4*mag z≤1 → ∀ j, Germ j F z)
    (u : ∀ z,4*mag z≤1 → mag (F z)≤e/(2:R)^(10*n))
    (realPart : ∀ x,4*norm x≤1 → f x=(F (real x)).re) :
    Book (fun x => 4*norm x≤1) δ n f e := by
  refine diskBook hc d h u ?_ realPart
  have v := le_trans (magNN _) (u (real 0) (by rw [magReal (le_refl _)]; grind))
  have t := Moments.pow_le (show (0:R)<17 by grind) (show (17:R)≤2^10 by grind) n
  rw [Moments.pow_mul_exp] at t
  have p := Moments.power_pos (show (0:R)<2 by grind) (10*n)
  have l := mul_le_mul_of_nonneg_right t v
  apply le_trans l
  have s (x : R) (l : 0<x) : x*(e/x)=e := by
    rw [Field.div_eq_mul_inv,show x*(e*x⁻¹)=e*(x*x⁻¹) by grind,
      Field.mul_inv_cancel (show x≠0 by grind),Semiring.mul_one]
  rw [s _ p]; exact le_refl _

variable {φ : (Nat → R) → R → R} {ψ : (Nat → R) → Map R}

theorem bookFamily (hc : CompleteUnit R) (d : 8*δ≤1)
    (anal : ∀ U, Deck m B U → ∀ z, 4*mag z≤1 → ∀ j, Germ j (ψ U) z)
    (cap : ∀ U, Deck m B U → ∀ z, 4*mag z≤1 → mag (ψ U z)≤e/(2:R)^(10*(n+1)))
    (agree : ∀ U, Deck m B U → ∀ y, 4*norm y≤1 → φ U y=(ψ U (real y)).re) :
    ∀ U, Deck m B U → Book (fun y => 4*norm y≤1) δ (n+1) (φ U) e :=
  fun U h => diskBookTiny hc d (anal U h) (cap U h) (agree U h)

#print axioms bookFamily
end Optical.Taper
