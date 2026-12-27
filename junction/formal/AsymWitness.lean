import BandSpatial
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure Point (R : Type) [Field R] [LT R] where
  b : R
  c : R
  A : R
  J : R
  D : R
  hb : 0 < b
  hc : 0 < c
  ha : 0 < A
  hj : 0 < J
  cap : A < 1/6
  unit : b+c=1
  angle : 6*A=b^2+c^2

/-- A1 is bounded above by ignoring the decay of the short arm. -/
def ua (z : Params R) := (1:R)/24 + z.m*(1/6)
def ub (z : Params R) := (1:R)/720 + z.m*(1/120+z.m*z.L*z.p)
def uq (w : Point R) (z : Params R) := w.J + w.b*z.m + ua z / (w.c*z.n)
def uv (z : Params R) := (z.d*z.t+1)^2 + (z.d*(z.Y+z.t)+1)^2/z.n

structure Witness (w : Point R) (H : R) (z : Params R) : Prop where
  K : 1 < z.K
  a : 0 < z.a
  L : z.L = 4*z.a
  length : z.L < 1
  mdef : z.m = z.a+z.K*(3*z.a)
  m : 0 < z.m
  slope : z.p = (z.m^3-(z.m-z.a)^3+z.K^2*(z.L-z.a)^3)/(3*z.m)
  sp : w.A < z.p
  ps : z.p < (1:R)/6
  t : 0 < z.t
  d : z.d = (H-1)*z.t
  n : z.n = 1+z.d
  dpos : 0 < z.d
  npos : 0 < z.n
  ypos : 0 < z.Y
  fits : z.Y+z.t < 1
  first : (z.n*z.t+1/z.n)*z.p < w.b*z.m*w.A
  last : uq w z < z.d*z.d*z.Y/z.n
  bend : ub z + uq w z * ua z + w.c*z.n*(w.D+ w.b*z.m*w.A+uv z) <
           w.c*z.n*(w.b*z.m*z.p)


end Asym
