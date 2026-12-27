import CorrectGrowth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
variable {ν x : R}

theorem numFloor (i : 0 ≤ r) (bp : 0 ≤ B) (yp : 0 ≤ (Y r).dd)
    (xp : 0 ≤ x) (z : 0 ≤ 1-r*x) (k : -h ≤ (G r).d) (hp : 0 ≤ h)
    (d0 : 2*d ≤ (G r).dd+2*x*(G r).d) (cap : 2 ≤ d*C) :
    d*(2*r-C*h) ≤ num2 G Y B r := by
  have := mul_le_mul_of_nonneg_left d0 i
  have := mul_le_mul_of_nonneg_left k z
  have := mul_le_mul_of_nonneg_right cap hp
  have := mul_nonneg (mul_nonneg i xp) hp
  have := mul_nonneg bp yp
  unfold num2
  grind

theorem numUpper (i : 0 ≤ r) (u : r ≤ b) (bp : 0 ≤ B)
    (yp : (Y r).v ≤ 1+r*(Y r).d) (yd : 0 ≤ (Y r).d)
    (xp : 0 ≤ x) (xq : x ≤ p) (z : ν ≤ 1-r*x)
    (v : 0 < ν) (gl : ν ≤ (G r).v) (k : -h ≤ (G r).d) (hp : 0 ≤ h)
    (cap : d+b*h+B*p ≤ ν^2) :
    d ≤ num1 G Y B r-x*num G Y B r := by
  have := YLow.product (le_of_lt v) (le_of_lt v) z gl
  have := mul_le_mul_of_nonneg_left k i
  have := mul_le_mul_of_nonneg_right u hp
  have := mul_le_mul_of_nonneg_left yp (mul_nonneg bp xp)
  have := mul_le_mul_of_nonneg_left xq bp
  have := mul_nonneg (mul_nonneg bp yd) (show 0 ≤ 1-r*x by grind)
  unfold num1 num
  grind

theorem mixed (i : 0 ≤ r) (bp : 0 ≤ B) (yp : 0 ≤ (Y r).v) (gp : 0 ≤ (G r).v)
    (d0 : 0 < d) (td : d ≤ (T r).d) (tdd : 0 ≤ (T r).dd+2*x*(T r).d)
    (lo : d ≤ num1 G Y B r-x*num G Y B r) :
    2*d^2 ≤ 2*num1 G Y B r*(T r).d+num G Y B r*(T r).dd := by
  have k : 0 ≤ num G Y B r := by
    have := mul_nonneg i gp
    have := mul_nonneg bp yp
    unfold num
    grind
  have := YLow.product (le_of_lt d0) (le_of_lt d0) lo td
  have := mul_nonneg k tdd
  grind

#print axioms mixed
end Correct
