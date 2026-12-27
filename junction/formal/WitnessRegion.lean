import WitnessGrowth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable [Euclidean R] {u : C R}

def sizeAt (c : R) (u : C R) := c*(1+mag u)

structure Region (a Z c : R) (u : C R) : Prop where
  pos : 0<a
  left : a≤4*u.re
  right : mag u≤2*Z
  big : 1048576≤c
  small : 1≤a^2*c
  radius : 64≤a*c

theorem Region.low (h : Region a Z c u) :
    1048576≤sizeAt c u ∧ 1+mag u≤sizeAt c u ∧ c≤sizeAt c u := by
  unfold sizeAt
  have v := h.big
  have := mul_le_mul_of_nonneg_right (show 1≤c by grind)
    (show 0≤1+mag u by have := magNN u; grind)
  have := mul_nonneg (show 0≤c by grind) (magNN u)
  grind

theorem Region.positive (h : Region a Z c u) : 2≤sizeAt c u := by
  have := h.low.1
  grind

theorem Region.mag2 (h : Region a Z c u) : mag (u*u)≤4*Z^2 := by
  have := Count.product (magNN _) (magNN _) h.right h.right
  rw [magMul]
  grind

theorem Region.lower (h : Region a Z c u) :
    a^2≤16*mag u^2 := by
  have p := h.pos
  have e := h.left
  have := Count.product (le_of_lt p) (le_of_lt p) e e
  rw [magSq]
  have := sq_nonneg (a:=u.im)
  grind

theorem Region.pole (h : Region a Z c u) (v : 0<x) :
    0 < mag (real x+u*u) ∧ x+a^2≤sizeAt c u*mag (real x+u*u) := by
  let d := mag (real x+u*u)
  have l : u.re*(x+mag u^2) ≤ mag u*d :=
    High.angle (magNN _) (magNN _) (magSq u) (shiftSquare x u)
  have p := h.pos
  have k := h.left
  have t : 0 < u.re := by grind
  have q := sq_nonneg (a:=mag u)
  have z := mul_pos t (show 0<x+mag u^2 by grind)
  have y : 0<mag u := lt_of_lt_of_le t (magRe u).2
  have d1 : 0<d := (mul_lt_mul_iff_of_pos_left y).mp (by grind)
  have e := h.lower
  have w : u.re*(x+a^2) ≤ 16*mag u*d := by
    have := mul_le_mul_of_nonneg_left
      (show x+a^2≤16*(x+mag u^2) by grind) (le_of_lt t)
    grind
  have a1 : 16 ≤ u.re*c := by
    have := mul_le_mul_of_nonneg_right k (show 0≤c by have := h.big; grind)
    have := h.radius
    grind
  have b := mul_le_mul_of_nonneg_right a1 (le_of_lt (mul_pos y d1))
  refine ⟨d1,(mul_le_mul_iff_of_pos_left t).mp ?_⟩
  have := mul_nonneg (show 0≤u.re*c by grind) (le_of_lt d1)
  change u.re*(x+a^2) ≤ u.re*(c*(1+mag u)*d)
  grind

theorem Region.inverse (h : Region a Z c u) (v : 0<x)
    {d : C R} (q : (real x+u*u)*d=real 1) :
    Size (sizeAt c u) 1 1 (real (x+a^2)*d) ∧ Size (sizeAt c u) 2 1 d := by
  have b := square h.pos
  have m := congrArg mag q
  rw [magMul,magReal zero_le_one] at m
  have l := mul_le_mul_of_nonneg_right (h.pole v).2 (magNN d)
  rw [Semiring.mul_assoc (sizeAt c u),m,Semiring.mul_one] at l
  refine ⟨Size.mk (by rw [magMul,magReal (by grind)]; exact l),?_⟩
  have t := h.positive
  have e := mul_le_mul_of_nonneg_left h.low.2.2 (le_of_lt b)
  have k := h.small
  have p := mul_le_mul_of_nonneg_right
    (show 1≤(x+a^2)*sizeAt c u by
      have := mul_nonneg (le_of_lt v) (show 0≤sizeAt c u by grind)
      grind) (magNN d)
  have r := mul_le_mul_of_nonneg_left l (show 0≤sizeAt c u by grind)
  unfold Size
  grind

#print axioms Region.inverse

end Witness
