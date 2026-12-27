import InverseArmTouch
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}

theorem absorb (ip : 0 < I) (kp : 0 < K) (zp : 0 < z) (e : 8*z*I=1) (lp : 0 < L)
    (area : z^2 ≤ K*L) (rate : r ≤ 4*K*I^2) :
    2*z+r*z*L ≤ 1056*K^2*I^3*L^2 := by
  have p3 : 0 < I^3 := by have := mul_pos (mul_pos ip ip) ip; grind
  have k : z^4 ≤ (K*L)^2 := by
    have := mul_le_mul_of_nonneg_right area (sq_nonneg (a:=z))
    have := mul_le_mul_of_nonneg_left area (le_of_lt (mul_pos kp lp))
    grind
  have u : 2*z ≤ 1024*K^2*I^3*L^2 := by
    have := mul_le_mul_of_nonneg_left k (le_of_lt p3)
    have := congrArg (fun a => a^3*z) e
    grind
  have v : r*z*L ≤ 32*K^2*I^3*L^2 := by
    have := mul_le_mul_of_nonneg_right rate (le_of_lt (mul_pos zp lp))
    have := mul_le_mul_of_nonneg_left area (le_of_lt (mul_pos (mul_pos kp p3) lp))
    have := congrArg (·*(4*K*I^2*z*L)) e
    grind
  grind

theorem curvatureAlgebra (ip : 0 < I) (kp : 0 < K) (zp : 0 < z) (e : 8*z*I=1)
    (area : z^2 ≤ K*L) (rate : r ≤ 4*K*I^2) (rp : 0 ≤ r)
    (load : L ≤ 2*u) (vp : 0 ≤ v) (weight : v ≤ z*L)
    (vari : 2*u^2 ≤ (-x)*(2*z+r*v)) :
    1 ≤ 2112*(-x)*K^2*I^3 := by
  have lp : 0 < L := (mul_lt_mul_iff_of_pos_left kp).mp (by have := mul_pos zp zp; grind)
  have s := absorb ip kp zp e lp area rate
  have tt := mul_le_mul_of_nonneg_left weight rp
  have nz : 0 < 2*z+r*v := by have := mul_nonneg rp vp; grind
  have d : 0 ≤ -x := (mul_le_mul_iff_of_pos_right nz).mp (by have := sq_nonneg (a:=u); grind)
  have k := mul_le_mul_of_nonneg_left (show 2*z+r*v ≤ 1056*K^2*I^3*L^2 by grind) d
  have t := mul_le_mul_of_nonneg_left load (le_of_lt lp)
  have y := mul_le_mul_of_nonneg_right load (show 0 ≤ 2*u by grind)
  apply (mul_le_mul_iff_of_pos_right (mul_pos lp lp)).mp
  grind

#print axioms curvatureAlgebra
end InverseArm
