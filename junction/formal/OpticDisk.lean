import OpticPoly
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def denom (c : R) (u : C R) := real 1+real c*u
def phi (c : R) (u : C R) := Pole.quot (real c+u) (denom c u)

theorem dFloor (x : mag u≤1) (c : R) : 1-norm c≤mag (denom c u) := by
  have y := floorAdd (real 1) (real c*u)
  rw [magReal zero_le_one,magMul] at y
  have := mul_le_mul_of_nonneg_left x (magNN (real c))
  unfold denom norm;grind
theorem dPos (h : norm c<1) (x : mag u≤1) : 0<mag (denom c u) := by
  have := dFloor x c
  grind
theorem phiEq (h : norm c<1) (x : mag u≤1) : phi c u*denom c u=real c+u :=
  Pole.times (dPos h x) _
theorem cSquare (h : norm c<1) : 0<1-c^2 := by
  have t := normSides c
  have := mul_pos (show 0<1-c by grind) (show 0<1+c by grind)
  grind
theorem phiDisk (h : norm c<1) (x : mag u≤1) : mag (phi c u)≤1 := by
  apply (mul_le_mul_iff_of_pos_right (dPos h x)).mp
  rw [←magMul,phiEq h x,Semiring.one_mul]
  apply sq_le (magNN _)
  have z := powWeak (magNN _) x 2
  have e := mul_nonneg (le_of_lt (cSquare h)) (show 0≤1-(mag u)^2 by grind)
  rw [magSq] at e
  rw [magSq,magSq]
  simp only [denom,addRe,addIm,mulRe,mulIm,realRe,realIm]
  grind

theorem phiCross (h : norm c<1) (x : mag u≤1) (y : mag v≤1) :
    (phi c u-phi c v)*(denom c u*denom c v) = real (1-c^2)*(u-v) := by
  rw [show (phi c u-phi c v)*(denom c u*denom c v)=
      phi c u*denom c u*denom c v-phi c v*denom c v*denom c u by
      apply Bridge.ext <;> simp <;> grind,phiEq h x,phiEq h y]
  apply Bridge.ext <;> simp [denom] <;> grind

theorem phiLip (h : norm c<1) (x : mag u≤1) (y : mag v≤1) :
    (1-2*norm c)*mag (phi c u-phi c v)≤mag (u-v) := by
  have j := congrArg mag (phiCross h x y)
  rw [magMul,magMul,magMul,magReal (le_of_lt (cSquare h))] at j
  have l : 0≤1-norm c := by grind
  have g := mulWeak l l (dFloor x c) (dFloor y c)
  have e := sq_nonneg (a:=norm c)
  have a := mul_le_mul_of_nonneg_left (show 1-2*norm c≤mag (denom c u)*mag (denom c v) by grind)
    (magNN (phi c u-phi c v))
  have := mul_nonneg (sq_nonneg (a:=c)) (magNN (u-v))
  grind
#print axioms phiLip
end Optical
