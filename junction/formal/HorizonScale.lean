import HorizonBox
import HorizonProduct
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {d N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

theorem squareCast (k : Nat) : (k:R)^2+2≤4*2^k := by
  induction k with
  | zero => rw [Semiring.natCast_zero,Semiring.pow_zero]; grind
  | succ k ih =>
    have := sq_nonneg (a:=(k:R)-1)
    rw [Semiring.natCast_succ,Semiring.pow_succ (2:R) k]; grind

theorem height (hp : 0<δ) (hs : δ≤s) (small : s≤9*δ) (j : 0<k) :
    δ*2^k*((18*δ)⁻¹)^k*s^(k-1) ≤ 1 := by
  have ps : 0<s := by grind
  have w := inv_pos_iff.mpr (show 0<18*δ by grind)
  have a := mul_le_mul_of_nonneg_right (show 2*s≤18*δ by grind) (le_of_lt w)
  rw [Field.mul_inv_cancel (by grind)] at a
  have l := powWeak (mul_nonneg (show 0≤2*s by grind) (le_of_lt w)) a k
  rw [Moments.pow_mul_base,Moments.pow_mul_base,Semiring.one_pow] at l
  have p := mul_le_mul_of_nonneg_right hs (High.pow_nn (le_of_lt ps) (k-1))
  rw [show s*s^(k-1)=s^(k-1)*s by grind,←Semiring.pow_succ,show k-1+1=k by omega] at p
  have := mul_le_mul_of_nonneg_left p (mul_nonneg
    (High.pow_nn (show (0:R)≤2 by grind) k) (High.pow_nn (le_of_lt w) k))
  grind

theorem size (hp : 0<δ) (hs : δ≤s) (small : s≤9*δ) (j : 0<k)
    (ok : 0≤M) (e : Abs x ((k:R)*(2*(M*((18*δ)⁻¹)^k))*s^(k-1))) :
    2^k*δ^2*x^2 ≤ 16*M^2 := by
  have q := mul_le_mul_of_nonneg_left (height hp hs small j)
    (mul_nonneg (Moments.cast_nn (R:=R) k) ok)
  have l := (e.scale (mul_nonneg (le_of_lt hp)
    (High.pow_nn (show (0:R)≤2 by grind) k))).up (show
    δ*2^k*((k:R)*(2*(M*((18*δ)⁻¹)^k))*s^(k-1)) ≤ 2*(k:R)*M by grind)
  have a := (l.mul l).2
  have := mul_le_mul_of_nonneg_right (squareCast (R:=R) k) (sq_nonneg (a:=M))
  apply (mul_le_mul_iff_of_pos_left (Moments.power_pos (show (0:R)<2 by grind) k)).mp
  have := sq_nonneg (a:=M)
  grind

end Horizon
end Prism
