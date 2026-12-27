import LensResponse
import OpticArm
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

variable {E : R → R}
theorem powerEq (e : Switch.BM.Exponential E) (x : R) (k : Nat) :
    E x^k=E ((k:R)*x) := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.natCast_zero,Semiring.zero_mul,e.zero]
  | succ k ih =>
    rw [Semiring.pow_succ,ih,←e.add,Semiring.natCast_succ,show ((k:R)+1)*x=(k:R)*x+x by grind]

theorem attenuate (e : Switch.BM.Exponential E) (w : Region d u z) (o : 0<h)
    (l : (j:R)≤(k:R)*h) :
    E (-2*(h*d)*z.re)^k≤((2:R)^j)⁻¹ := by
  have i := powWeak (show (0:R)≤2 by grind) (show 2≤E 1 by have := e.lower 1;grind) j
  have t := mul_le_mul_of_nonneg_left w.left (mul_nonneg (cast_nn k) (le_of_lt o))
  have m : 0<(2:R)^j := lt_of_lt_of_le zero_lt_one
    (by have := High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le j);rw [Semiring.pow_zero] at this;exact this)
  apply (mul_le_mul_iff_of_pos_left m).mp
  rw [Field.mul_inv_cancel (show (2:R)^j≠0 by grind),powerEq e]
  apply le_trans (mul_le_mul_of_nonneg_right i (le_of_lt (e.pos _)))
  rw [powerEq e,←e.add,←e.zero]
  apply e.mono
  rw [e.zero]
  grind

def tolerance (n : Nat) : R := 97*((2:R)^(120*n))⁻¹

theorem dyadic (n : Nat) (i : 0<n) :
    16*((2:R)^(120*n))⁻¹≤1 ∧ tolerance (R:=R) n≤1 ∧ 256*tolerance n*((2:R)^(100*n))≤1 := by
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
  unfold tolerance
  grind
#print axioms dyadic
end Optical.Lens
