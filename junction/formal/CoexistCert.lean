import CoexistNumbers
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure Params (R : Type) where
  K : R
  a : R
  L : R
  m : R
  p : R
  t : R
  d : R
  n : R
  Y : R

/-- A1 is bounded above by ignoring the decay of the short arm. -/
def ua (z : Params R) := (1:R)/24 + z.m*(1/6)
def ub (z : Params R) := (1:R)/720 + z.m*(1/120+z.m*z.L*z.p)
def uq (z : Params R) := (1:R)/6 + (1:R)/2*z.m + ua z / ((1:R)/2*z.n)
def uv (z : Params R) := (z.d*z.t+1)^2 + (z.d*(z.Y+z.t)+1)^2/z.n

structure Cert (z : Params R) : Prop where
  K : 1 < z.K
  a : 0 < z.a
  L : z.L = 4*z.a
  length : z.L < 1
  mdef : z.m = z.a+z.K*(3*z.a)
  m : 0 < z.m
  slope : z.p = (z.m^3-(z.m-z.a)^3+z.K^2*(z.L-z.a)^3)/(3*z.m)
  sp : (1:R)/12 < z.p
  ps : z.p < (1:R)/6
  t : 0 < z.t
  d : z.d = (z.K-1)*z.t
  n : z.n = 1+z.d
  dpos : 0 < z.d
  npos : 0 < z.n
  endp : z.Y = z.m/z.n
  ypos : 0 < z.Y
  fits : z.Y+z.t < 1
  near : (2:R)/9 < z.K*z.L*z.L
  close : z.K*z.L*z.L < (2:R)/9+1/1000000000000
  first : (z.n*z.t+1/z.n)*z.p < (1:R)/2*z.m*(1/12)
  last : uq z < z.d*z.d*z.Y/z.n
  bend : ub z + uq z * ua z + (1:R)/2*z.n*(1/120+ (1:R)/2*z.m*(1/12)+uv z) <
           (1:R)/2*z.n*((1:R)/2*z.m*z.p)

namespace Sample
open Q
def one := lit 1
def C := lit (10^224)
def A := lit 471404520792 / lit (4*10^124)
def L := lit 4 * A
def M := A+C*(lit 3*A)
-- The middle cubic term is subtracted via a positive expansion around M-A.
def H := C*(lit 3*A)
def p := (lit 3*H*H*A + lit 3*H*A*A + A*A*A + C*C*(lit 3*A)*(lit 3*A)*(lit 3*A)) / (lit 3*M)
def T := one / lit (10^98)
def D := lit (10^224-1)*T
def N := one+D
def Y := M/N
def A1 := one/lit 24+M*(one/lit 6)
def A2 := one/lit 720+M*(one/lit 120+M*L*p)
def Qstar := one/lit 6+one/lit 2*M+A1/(one/lit 2*N)
def V := (D*T+one)*(D*T+one)+(D*(Y+T)+one)*(D*(Y+T)+one)/N

theorem arithmetic (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] :
    val R one < val R C ∧ val R L < val R one ∧
    val R (one/lit 12) < val R p ∧ val R p < val R (one/lit 6) ∧
    val R (Y+T) < val R one ∧ val R (lit 2/lit 9) < val R (C*L*L) ∧
    val R (C*L*L) < val R (lit 2/lit 9+one/lit 1000000000000) ∧
    val R ((N*T+one/N)*p) < val R (one/lit 2*M*(one/lit 12)) ∧
    val R Qstar < val R (D*D*Y/N) ∧
    val R (A2 + Qstar*A1 + one/lit 2*N*(one/lit 120 + one/lit 2*M*(one/lit 12) + V)) <
    val R (one/lit 2*N*(one/lit 2*M*p)) := by
  repeat' apply And.intro
  all_goals apply Q.lt; decide +kernel

#print axioms arithmetic
end Sample
end Coexist
