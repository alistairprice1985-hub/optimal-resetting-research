import GrowthData
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}

namespace GrowthPower
theorem two (i : Nat) : 0<(2:R)^i := power_pos (by grind) i
theorem inc (l : i≤j) : (2:R)^i≤2^j := by
  induction l with
  | refl => exact le_refl _
  | @step j _ ih =>
    rw [Semiring.pow_succ]
    have := two (R:=R) j
    grind

theorem below (n : Nat) : (n:R)+1≤(2:R)^n := by
  induction n with
  | zero => rw [Semiring.natCast_zero,Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.natCast_succ,Semiring.pow_succ]
    have := cast_nn (R:=R) n; grind

theorem mass (l : 2≤n) : 576*10^44*(n:R)^2*(8:R)^n≤(2:R)^(90*n) := by
  have p : (n:R)≤(2:R)^n := by have := below (R:=R) n; grind
  have q : (n:R)^2≤(2:R)^(2*n) := by
    rw [show 2*n=n+n by omega,Semiring.pow_add]
    have := mulWeak (cast_nn n) (cast_nn n) p p; grind
  have c : 576*10^44≤(2:R)^(85*n) := by
    apply le_trans _ (inc (i:=170) (by omega)); grind
  rw [show 90*n=85*n+2*n+3*n by omega,Semiring.pow_add,Semiring.pow_add,
    ←pow_mul_exp (2:R) 3 n,show (2:R)^3=8 by grind]
  exact mul_le_mul_of_nonneg_right (mulWeak (by grind) (sq_nonneg (a:=(n:R))) c q)
    (le_of_lt (power_pos (by grind) _))

theorem width (l : 2≤n) : 256*10^12*(n:R)≤(2:R)^(30*n) := by
  have p : (n:R)≤(2:R)^n := by have := below (R:=R) n; grind
  have c : 256*10^12≤(2:R)^(29*n) := by
    apply le_trans _ (inc (i:=58) (by omega)); grind
  rw [show 30*n=29*n+n by omega,Semiring.pow_add]
  exact mulWeak (by grind) (cast_nn n) c p

theorem disk (l : 2≤n) : (17:R)^(n+1)≤(2:R)^(10*n) := by
  have k := pow_le (show (0:R)<17 by grind) (show (17:R)≤2^5 by grind) (n+1)
  rw [pow_mul_exp] at k
  exact le_trans k (inc (by omega))

theorem fee (l : 2≤n) : (17:R)^(n+1)*256≤(2:R)^(30*n) := by
  have p := mul_le_mul_of_nonneg_right (disk (R:=R) l) (show (0:R)≤256 by grind)
  rw [show (256:R)=2^8 by grind, ←Semiring.pow_add] at p
  exact le_trans (by rw [show (256:R)=2^8 by grind]; exact p) (inc (i:=10*n+8) (by omega))

theorem expN (exp : Switch.BM.Exponential E) (j : Nat) : (2:R)^j≤E (j:R) := by
  induction j with
  | zero => rw [Semiring.natCast_zero,Semiring.pow_zero,exp.zero]; exact le_refl _
  | succ n ih =>
    rw [Semiring.natCast_succ,Semiring.pow_succ,exp.add]
    exact mulWeak (le_of_lt (two n)) (by grind) ih (by have := exp.lower 1; grind)
end GrowthPower
end Optical.Taper
