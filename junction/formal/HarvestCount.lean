import GrowthData
import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}

namespace Harvest


theorem fourth (p : 1≤x) : x≤x^4 := by
  have j := mul_le_mul_of_nonneg_right p (show 0≤x by grind)
  have i := mul_le_mul_of_nonneg_right p (sq_nonneg (a:=x))
  have k := mul_le_mul_of_nonneg_right p (le_of_lt (power_pos (show 0<x by grind) 3))
  grind

/-- Find the first integer whose scaled fourth power covers the target. -/
theorem choice (hc : CompleteUnit R) (p : 10^160<A) :
    ∃ m : Nat, 1≤m ∧ 1≤(m:R) ∧ A≤10^88*(m:R)^4 ∧ 10^86*(m:R)^4≤A := by
  have u : ∃ n : Nat, A≤10^88*(n:R)^4 := by
    obtain ⟨j,l,_⟩ := DiskProof.stepCount hc (show (0:R)<1 by grind) (show 0<A by grind)
    have := fourth (show 1≤(j:R) by grind)
    exact ⟨j,by grind⟩
  obtain ⟨n,l⟩ := u
  induction n with
  | zero => rw [Semiring.natCast_zero] at l; grind
  | succ n ih =>
    by_cases j : A≤10^88*(n:R)^4
    · exact ih j
    have w : 1≤(n:R) := by
      cases n with
      | zero => rw [Semiring.natCast_succ,Semiring.natCast_zero] at l;grind
      | succ v => rw [Semiring.natCast_succ];have := cast_nn (R:=R) v; grind
    have m := pow_le (show 0<(n:R)+1 by grind) (show (n:R)+1≤2*(n:R) by grind) 4
    refine ⟨n+1,by omega,?_,l,?_⟩ <;> rw [Semiring.natCast_succ] <;> grind

theorem reflect2 (p : 0<y) (q : x^2≤y^2) : x≤y := by
  by_cases l : x≤y
  · exact l
  have := mul_pos (show 0<x-y by grind) (show 0<x+y by grind)
  grind

theorem reflect16 (p : 0<y) (q : x^16≤y^16) : x≤y := by
  apply reflect2 p
  apply reflect2 (power_pos p 2)
  apply reflect2 (power_pos (power_pos p 2) 2)
  apply reflect2 (power_pos (power_pos (power_pos p 2) 2) 2)
  grind

theorem spare (p : 10^160<A) (l : A≤10^88*x^4) : 1024*A≤x^16 := by
  have j : 10^72≤x^4 := by grind
  have k := pow_le (show (0:R)<10^72 by grind) j 3
  have t : 1024*10^88≤x^12 := by grind
  have t₁ := mul_le_mul_of_nonneg_right t (le_of_lt (show 0<x^4 by grind))
  grind

#print axioms choice
#print axioms spare
end Harvest
end Optical.Taper
