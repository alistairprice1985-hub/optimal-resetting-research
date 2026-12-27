import ClearCoeff
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}


def left (a d p : R) (i : Nat) :=
  coeffs (a+1) i+coeffs (a+1) i+coeffs (a+1) i+coeffs (d+1) i+coeffs (d+p) i
def bottom (a d : R) (i : Nat) := coeffs a i+coeffs d i+(coeffs a i+coeffs d i)
def right (a d p : R) (i : Nat) := coeffs (a+p) i+bottom a d i
def value (a d p : R) (i : Nat) := Reflect.ratio a d p (2*i+2)

theorem equal0 (a d p : R) : left a d p 0=right a d p 0 := by
  have h (a : R) : coeffs a 0=1 := by
    unfold coeffs
    rw [show 2*0=0 by omega, Semiring.pow_zero,Tower.fac]
    exact Field.mul_inv_cancel (by grind)
  simp only [left,right,bottom,h]
  grind

theorem multiply (x : R) (i : Nat) :
    coeffs x i*Tower.fac (2*i)=x^(2*i) := by
  unfold coeffs
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by have := Tower.pos (R:=R) (2*i); grind),
    Semiring.mul_one]

theorem scaledDen (a d : R) (i : Nat) :
    bottom a d i * Tower.fac (2*i+2) = Reflect.den a d (2*i+2) := by
  have h : bottom a d i * Tower.fac (2*i)=2*(a^(2*i)+d^(2*i)) := by
    unfold bottom
    have := multiply a i
    have := multiply d i
    grind
  rw [Tower.fac,Tower.fac,Reflect.den,show 2*i+2-2=2*i by omega]
  rw [show bottom a d i * (((2*i+2:Nat):R)*(((2*i+1:Nat):R)*Tower.fac (2*i))) =
    ((2*i+2:Nat):R)*((2*i+1:Nat):R)*(bottom a d i*Tower.fac (2*i)) by grind,h,
    Semiring.natCast_succ (2*i+1)]
  grind

theorem scaledNum (a d p : R) (i : Nat) :
    (left a d p i-right a d p i)*Tower.fac (2*i)=Reflect.num a d p (2*i) := by
  unfold left right bottom Reflect.num
  have := multiply (a+1) i
  have := multiply (d+1) i
  have := multiply (d+p) i
  have := multiply (a+p) i
  have := multiply a i
  have := multiply d i
  grind

theorem positive (h : 0<a) (d : R) (i : Nat) : 0<bottom a d i := by
  apply (mul_lt_mul_iff_of_pos_right (Tower.pos (R:=R) (2*i+2))).mp
  rw [Semiring.zero_mul,scaledDen]
  exact Reflect.denPos h d i

theorem identity (h : 0<a) (d p : R) (i : Nat) :
    shift (left a d p) i-shift (right a d p) i=value a d p i * bottom a d i := by
  have g := scaledNum a d p (i+1)
  rw [show 2*(i+1)=2*i+2 by omega] at g
  have u : Reflect.ratio a d p (2*i+2)*Reflect.den a d (2*i+2)=Reflect.num a d p (2*i+2) := by
    rw [Reflect.ratio,Field.div_eq_mul_inv,Semiring.mul_assoc,
      Field.inv_mul_cancel (by have := Reflect.denPos h d i; grind),Semiring.mul_one]
  have j : (shift (left a d p) i-shift (right a d p) i)*Tower.fac (2*i+2)=
      value a d p i*bottom a d i*Tower.fac (2*i+2) := by
    rw [Semiring.mul_assoc (value a d p i),scaledDen]
    exact g.trans u.symm
  have k := Tower.pos (R:=R) (2*i+2)
  exact le_antisymm ((mul_le_mul_iff_of_pos_right k).mp (by grind))
    ((mul_le_mul_iff_of_pos_right k).mp (by grind))

end Clear

