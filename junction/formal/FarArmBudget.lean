import FarArmSecond
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
variable {m : Nat→R→R} {v₀ : R → YLow.Jet R}

structure Sums (m : Nat→R→R) : Prop where
  ladder : Ladder m 3
  positive : ∀ i x,0<x → 0≤m i x
  nonnegative : ∀ i x,0<x → 0≤hit m i x

theorem Sums.unit (p₀ : Sums m) (i : 0<x) : 0≤x*m 0 x ∧ x*m 0 x≤1 := by
  have h :=p₀.nonnegative 0 x i
  rw [hit] at h
  exact ⟨mul_nonneg (le_of_lt i) (p₀.positive 0 x i),by grind⟩

theorem Sums.shrink (p₀ : Sums m) (a : 0<δ) (l : δ≤x)
    (i : Nat) : m i x≤δ⁻¹^(i+1) := by
  have z:=lt_of_lt_of_le a l
  induction i with
  | zero =>
    have :=mul_le_mul_of_nonneg_right l (p₀.positive 0 x z)
    have :=p₀.unit z
    apply (mul_le_mul_iff_of_pos_left a).mp
    rw [Semiring.pow_one,Field.mul_inv_cancel (by grind)]
    grind
  | succ i k =>
    have y:=p₀.nonnegative (i+1) x z
    rw [hit] at y
    have :=mul_le_mul_of_nonneg_right l (p₀.positive (i+1) x z)
    apply (mul_le_mul_iff_of_pos_right a).mp
    rw [Semiring.pow_succ,Semiring.mul_assoc,Field.inv_mul_cancel (by grind)]
    grind

def cost (δ : R) := 384*δ⁻¹^4+δ⁻¹^3

theorem costPos (l : 0<δ) : 0≤cost δ := by
  have i:=inv_pos_iff.mpr l
  have :=power_pos i 4
  have :=power_pos i 3
  unfold cost;grind

theorem Sums.limit (p₀ : Sums m) (i : 0<a) (j : a≤384) (l : 0<δ) (w : δ≤x) :
    -cost δ≤residual m a 3 x ∧ residual m a 3 x≤cost δ := by
  have k:=lt_of_lt_of_le l w
  have z:=p₀.unit i
  have y:=mul_nonneg (le_of_lt i) (p₀.nonnegative 0 a i)
  have u : a*hit m 0 a≤384:=by
    have :=mul_nonneg (le_of_lt i) z.1
    rw [hit];grind
  have v:=p₀.shrink l w 3
  have t : hit m 3 x≤δ⁻¹^3:=by
    have :=p₀.shrink l w 2
    have :=mul_nonneg (le_of_lt k) (p₀.positive 3 x k)
    rw [show (3:Nat)=2+1 by rfl,hit]
    grind
  have :=mul_le_mul_of_nonneg_right u (p₀.positive 3 x k)
  have :=mul_le_mul_of_nonneg_right z.2 (p₀.nonnegative 3 x k)
  have :=mul_nonneg y (p₀.positive 3 x k)
  have :=mul_nonneg z.1 (p₀.nonnegative 3 x k)
  have :=power_pos (inv_pos_iff.mpr l) 3
  have :=power_pos (inv_pos_iff.mpr l) 4
  unfold residual cost
  grind (ematch := 0)
#print axioms Sums.limit

end FarArm

