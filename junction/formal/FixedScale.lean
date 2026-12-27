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



open Witness (Size)
theorem raiseSize (p : Size B n x z₀) (h : 1≤B) (l : n≤k) :
    Size B k x z₀ := by
  have e := le_trans (magNN _) p
  have u : 0≤x := (mul_le_mul_iff_of_pos_left (Moments.power_pos (show 0<B by grind) n)).mp
    (by rw [Semiring.mul_zero]; exact e)
  exact p.weaken h l (le_refl _) u

theorem addSize (p : Size B n x z₀) (q : Size B n y z₁) :
    Size B n (x+y) (z₀+z₁) := by
  unfold Size at *
  have t := magAdd z₀ z₁
  grind

theorem fixedScale (z : C R) (kp : 0<K) (ap : 0<a) (_zp : 0<Z)
    (ae : a^2=K*s) (ze : Z^2=K*r)
    (l : a≤4*z.re) (u : mag z≤2*Z)
    (identity : A=256*mag z*mag z*(a^2)⁻¹) :
    16≤A ∧ 0<K⁻¹*mag (z*z) ∧ K⁻¹*mag (z*z)≤4*r ∧
      K⁻¹*mag (z*z)≤A*s ∧ Size A 1 (K*s) (z*z) := by
  have e := magSq z
  have i := sq_nonneg (a:=z.im)
  have j := powWeak (le_of_lt ap) l 2
  have q := square ap
  have v : 0<mag z*mag z := by grind
  have w : 0<(a^2) := square ap
  have g := Field.inv_mul_cancel (show a^2≠0 by grind)
  have price : A*(a^2)=256*mag z*mag z := by
    rw [identity,Semiring.mul_assoc, g]; grind
  have ub := powWeak (magNN z) u 2
  have t := Field.mul_inv_cancel (show K≠0 by grind)
  unfold Size
  rw [magMul]
  refine ⟨(mul_le_mul_iff_of_pos_right w).mp (by grind),mul_pos (inv_pos_iff.mpr kp) v,
    (mul_le_mul_iff_of_pos_left kp).mp ?_,(mul_le_mul_iff_of_pos_left kp).mp ?_,?_⟩
  · rw [←Semiring.mul_assoc, t]; grind
  · rw [←Semiring.mul_assoc, t]; grind
  grind

#print axioms fixedScale

end Prism
