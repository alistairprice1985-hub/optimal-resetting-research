import ShortUnique
import Coexist
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short Coexist
namespace ShapeTest
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r p a h q μ B d T L y x k c t : R}

/-- M and P are normalized by the mass n of the long arm. μ=m/n, B=bm.
U and V are normalized responses at the test rate. -/
structure Point (μ B p q a r W Z M : R) where
  P : R
  X : R
  Y : R
  U : R
  V : R
  pp : 0 ≤ Z
  inc : Z ≤ P
  xx : 1 ≤ X
  yy : 1 ≤ Y
  ww : 1+a*r ≤ W
  short : Stieltjes 1 p r U
  long : Stieltjes 1 q r V
  formula : M = P+μ*X*U+(Y+B*r*W*U)*V

variable {W Z M : R}
namespace Point
variable (v : Point μ B p q a r W Z M)
include v

theorem gain0 (pr : 0 ≤ r) (pp : 0 ≤ p) (ap : 0 ≤ a) (s : a ≤ p) :
    1-p*r ≤ v.X*v.U ∧ 1-(p-a)*r ≤ W*v.U := by
  have u := jensen v.short pr pp
  have up := stPos v.short zero_lt_one pr pp
  have b := mul_nonneg pr pp
  have w := mul_le_mul_of_nonneg_right v.ww (le_of_lt up)
  have j := mul_le_mul_of_nonneg_right v.xx (le_of_lt up)
  have z := mul_nonneg b b
  have m := mul_nonneg pr ap
  have i : 0 < 1+r*p := by grind
  constructor
  · apply (mul_le_mul_iff_of_pos_left i).mp
    have := mul_le_mul_of_nonneg_left j (le_of_lt i)
    grind
  · have := mul_nonneg b (mul_nonneg pr (show 0 ≤ p-a by grind))
    apply (mul_le_mul_iff_of_pos_left i).mp
    have := mul_le_mul_of_nonneg_left w (le_of_lt i)
    have := mul_le_mul_of_nonneg_left u m
    grind

theorem low (pr : 0 ≤ r) (pp : 0 ≤ p) (qp : 0 ≤ q)
    (ap : 0 ≤ a) (h : a ≤ p) (bp : 0 < B) (mp : 0 ≤ μ) (rd : r ≤ d)
    (kp : 0 < k) (margin : (μ*p+k)*(1+q*d) ≤ B*(1-(p-a)*d)-q) :
    Z+μ+1+k*r ≤ M := by
  have u := v.gain0 pr pp ap h
  have vp := stPos v.long zero_lt_one pr qp
  have m := mul_le_mul_of_nonneg_left u.1 mp
  have j := mul_le_mul_of_nonneg_left rd (show 0 ≤ p-a by grind)
  have b := mul_nonneg (le_of_lt bp) pr
  have l := mul_le_mul_of_nonneg_left (show 1-(p-a)*d ≤ W*v.U by grind) b
  have i := mul_le_mul_of_nonneg_left rd qp
  have n := mul_nonneg mp pp
  have g := mul_le_mul_of_nonneg_left i (show 0 ≤ μ*p+k by grind)
  have z : (1+(μ*p+k)*r)*(1+r*q) ≤ v.Y+B*r*W*v.U := by
    have m := mul_le_mul_of_nonneg_right (show (μ*p+k)*(1+r*q)+q ≤ B*(1-(p-a)*d) by grind) pr
    have := v.yy
    grind
  have c := mul_le_mul_of_nonneg_right z (le_of_lt vp)
  have e := mul_le_mul_of_nonneg_left (jensen v.long pr qp)
    (show 0 ≤ 1+(μ*p+k)*r by have := mul_nonneg (show 0 ≤ μ*p+k by grind) pr; grind)
  rw [v.formula]
  have := v.inc
  grind

theorem high (pr : 0 ≤ r) (pp : 0 ≤ p) (qp : 0 ≤ q)
    (mp : 0 ≤ μ)
    (margin : (Z+μ+1)*(1+r*p)*(1+r*q)<B*r*W) :
    Z+μ+1 < M := by
  have u := jensen v.short pr pp
  have l := jensen v.long pr qp
  have up := stPos v.short zero_lt_one pr pp
  have vp := stPos v.long zero_lt_one pr qp
  have k := mul_le_mul_of_nonneg_left l (show 0 ≤ (1+r*p)*v.U by grind)
  have z := mul_le_mul_of_nonneg_left (show 1 ≤ (1+r*p)*v.U*((1+r*q)*v.V) by grind)
    (show 0 ≤ Z+μ+1 by have := v.pp; grind)
  have h := mul_lt_mul_of_pos_right margin (mul_pos up vp)
  have j := mul_nonneg (mul_nonneg mp (show 0 ≤ v.X by have := v.xx; grind)) (le_of_lt up)
  have i := mul_nonneg (show 0 ≤ v.Y by have := v.yy; grind) (le_of_lt vp)
  have := v.pp
  have := v.inc
  rw [v.formula]
  grind

end Point
#print axioms Point.low
#print axioms Point.high
end ShapeTest
