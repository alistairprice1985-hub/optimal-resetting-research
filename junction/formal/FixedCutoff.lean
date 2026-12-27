import FixedFrame
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}

theorem largeEnough (bp : 0<b) (ap : 0<a) (gp : 0<g) (dp : 0<d) (B : R) (n : Nat) :
    ∃ L,1≤L ∧ 1+24*B^2/(b*a*g)≤L^2 ∧ 10000*(n:R)≤d*L := by
  let u := 24*B^2/(b*a*g)
  let v := 10000*(n:R)*d⁻¹
  have pos := mul_pos (mul_pos bp ap) gp
  have a₀ : 0≤u := by
    unfold u; rw [Field.div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (by grind) sq_nonneg) (le_of_lt (inv_pos_iff.mpr pos))
  have v₀ : 0≤v :=
    mul_nonneg (mul_nonneg (by grind) (cast_nn _)) (le_of_lt (inv_pos_iff.mpr dp))
  have h : v*d=10000*(n:R) := by
    unfold v
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have l : 1≤1+u+v := by grind
  have j := mul_le_mul_of_nonneg_right l (show 0≤1+u+v by grind)
  have k := mul_nonneg a₀ (le_of_lt dp)
  exact ⟨1+u+v,l,show 1+u≤(1+u+v)^2 by grind,by grind⟩

#print axioms largeEnough

end Optical.Taper.Fixed
