import AsymJensen
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {h q v : R}
def a1 (z : Params R) := (1:R)/24 + z.m*(1/6-z.p)
def a2 (z : Params R) (h : R) := (1:R)/720 + z.m*(1/120-(1:R)/6*z.p+h)
def beta (w : Point R) (z : Params R) := w.J+w.b*z.m
def delta (w : Point R) (z : Params R) := w.D+w.b*z.m*(w.A-z.p)
def weight (w : Point R) (z : Params R) := w.c*z.n
def slope (w : Point R) (z : Params R) (q : R) := a1 z + weight w z * (beta w z-q)
def bend (w : Point R) (z : Params R) (h q v : R) := a2 z h + weight w z * (delta w z - beta w z*q + v)

theorem wpos (e : Witness w H z) : 0 < weight w z := mul_pos w.hc e.npos

theorem aPos (e : Witness w H z) : 0 < a1 z ∧ a1 z ≤ ua z := by
  have i := mul_pos e.m (show 0 < (1:R)/6-z.p by have := e.ps; grind)
  have j := frac (show (0:R)<24 by grind)
  have u := mul_pos e.m (spPos e)
  unfold a1 ua
  grind

theorem startSlope (e : Witness w H z) (u : q ≤ z.n*z.t+1/z.n) : 0 < slope w z q := by
  have l : q < beta w z := by
    have := (firstBound e u).2
    have := w.hj
    unfold beta
    grind
  have i := mul_pos (wpos e) (show 0 < beta w z-q by grind)
  have j := (aPos e).1
  unfold slope
  grind

theorem upperSlope (e : Witness w H z) : slope w z q ≤ weight w z * (uq w z-q) := by
  have eq : weight w z * (ua z / weight w z) = ua z := by
    rw [Field.div_eq_mul_inv,show weight w z * (ua z * (weight w z)⁻¹) =
      ua z * (weight w z * (weight w z)⁻¹) by grind,
      Field.mul_inv_cancel (show weight w z ≠ 0 by have := wpos e; grind)]
    grind
  change a1 z+weight w z*(beta w z-q) ≤ weight w z*(beta w z+ua z/weight w z-q)
  have := (aPos e).2
  grind

theorem endSlope (e : Witness w H z) (u : z.d*z.d*z.Y/z.n ≤ q) : slope w z q < 0 := by
  have g := lt_of_lt_of_le e.last u
  have := mul_neg_of_pos_of_neg (wpos e) (show uq w z-q < 0 by grind)
  exact lt_of_le_of_lt (upperSlope e) this

theorem identity (s : slope w z q = 0) :
    bend w z h q v = a2 z h + q * a1 z + weight w z * (delta w z + (v-q^2)) := by
  unfold slope at s
  have := congrArg (q * ·) s
  unfold bend
  grind

theorem down (e : Witness w H z) (sh : h ≤ z.m*z.L*z.p) (lg : v-q^2 ≤ uv z)
    (s : slope w z q = 0) : bend w z h q v < 0 := by
  have wp := wpos e
  have qbound : q ≤ uq w z := by
    have := upperSlope (q:=q) e
    apply (mul_le_mul_iff_of_pos_left wp).mp
    grind
  have nn : 0 ≤ q := by
    have ap := (aPos e).1
    have bp : 0 < beta w z := by
      have := mul_pos w.hb e.m
      have := w.hj
      unfold beta; grind
    have := mul_pos wp bp
    unfold slope at s
    apply (mul_le_mul_iff_of_pos_left wp).mp
    grind
  have prod := le_trans (mul_le_mul_of_nonneg_left (aPos e).2 nn)
      (mul_le_mul_of_nonneg_right qbound (le_trans (le_of_lt (aPos e).1) (aPos e).2))
  have short : a2 z h ≤ ub z := by
    have a := mul_pos (frac (show (0:R)<6 by grind)) (spPos e)
    unfold a2 ub
    have := mul_le_mul_of_nonneg_left
      (show (1:R)/120-(1:R)/6*z.p+h ≤ 1/120+z.m*z.L*z.p by grind) (le_of_lt e.m)
    grind
  have margin : ub z + uq w z * ua z + weight w z * (delta w z+uv z) < 0 := by
    have i := e.bend
    unfold weight delta
    grind
  have := mul_le_mul_of_nonneg_left lg (le_of_lt wp)
  rw [identity s]
  grind
#print axioms down

end Asym
