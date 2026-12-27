import AsymSharp
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym.Rev
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {q v h : R}
def first (w : Point R) (z : Params R) := (1:R)/24+z.m*w.c*(w.J-z.p)
def second (w : Point R) (z : Params R) (h : R) := (1:R)/720+z.m*w.c*(w.D-w.J*z.p+h)
def beta (w : Point R) (z : Params R) := (1:R)/6+w.c*w.b*z.m
def delta (w : Point R) (z : Params R) := (1:R)/120+w.c*w.b*z.m*(w.A-z.p)
def slope (w : Point R) (z : Params R) (q : R) := first w z+z.n*(beta w z-q)
def bend (w : Point R) (z : Params R) (h q v : R) :=
  second w z h+z.n*(delta w z-beta w z*q+v)
structure Test (w : Point R) (z : Params R) : Prop where
  ps : z.p<w.J
  start : (z.n*z.t+1/z.n)*z.p<w.c*w.b*z.m*w.A
  stop : first w z+z.n*beta w z<z.d*z.d*z.Y
  cap : first w z+z.n*beta w z<z.n*z.m
  down : second w z (z.m*z.L*z.p)+z.m*first w z+z.n*(delta w z+uv z)<0

theorem fpos (e : Witness w H z) (a : Test w z) : 0 < first w z := by
  have := mul_pos (mul_pos e.m w.hc) (show 0 < w.J-z.p by have := a.ps; grind)
  have := frac (show (0:R)<24 by grind)
  unfold first
  grind

theorem firstBound (a : Witness w H z) (e : Test w z) (b : q ≤ z.n*z.t+1/z.n) :
    q*z.p < w.c*w.b*z.m*w.A ∧ q < w.c*w.b*z.m := by
  have i := spPos a
  have j := mul_pos (mul_pos w.hc w.hb) a.m
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (le_of_lt i)) e.start
  have t := mul_lt_mul_of_pos_left a.sp j
  exact ⟨l,(mul_lt_mul_iff_of_pos_right i).mp (lt_trans l t)⟩

theorem startSlope (e : Witness w H z) (a : Test w z) (u : q ≤ z.n*z.t+1/z.n) :
    0 < slope w z q := by
  have l : q < beta w z := by
    have := (firstBound e a u).2
    have := frac (show (0:R)<6 by grind)
    unfold beta
    grind
  have := mul_pos e.npos (show 0 < beta w z-q by grind)
  have := fpos e a
  unfold slope
  grind

theorem endSlope (e : Witness w H z) (a : Test w z) (u : z.d*z.d*z.Y/z.n ≤ q) :
    slope w z q < 0 := by
  have i := mul_le_mul_of_nonneg_left u (le_of_lt e.npos)
  rw [cancel _ e.npos] at i
  have := a.stop
  unfold slope
  grind

theorem down (e : Witness w H z) (a : Test w z)
    (sh : h ≤ z.m*z.L*z.p) (lg : v-q^2 ≤ uv z) (s : slope w z q = 0) :
    bend w z h q v < 0 := by
  have k := a.cap
  unfold slope at s
  have l : q<z.m := (mul_lt_mul_iff_of_pos_left e.npos).mp (by grind)
  have b : second w z h ≤ second w z (z.m*z.L*z.p) := by
    have := mul_le_mul_of_nonneg_left sh (le_of_lt (mul_pos e.m w.hc))
    unfold second; grind
  have := mul_lt_mul_of_pos_right l (fpos e a)
  have := mul_le_mul_of_nonneg_left lg (le_of_lt e.npos)
  have := congrArg (q * ·) s
  have := a.down
  unfold bend
  grind
#print axioms down
end Asym.Rev
