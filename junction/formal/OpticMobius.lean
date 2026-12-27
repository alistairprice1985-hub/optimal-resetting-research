import OpticDisk
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
theorem mobius {A D Q Y : C R} (h : norm c<1) (p : 0<mag D) (i : mag Y≤1)
    (e : Q*D=A) (t : Y*(D-real c*A)=A-real c*D) :
    Q=phi c Y := by
  apply Pole.cancel (dPos h i)
  rw [phiEq h i]
  apply Pole.cancel p
  rw [show Q*denom c Y*D=(Q*D)*denom c Y by apply Bridge.ext <;> simp <;> grind,e]
  have k : A*denom c Y=(real c+Y)*D+(A-real c*D-Y*(D-real c*A)) := by
    apply Bridge.ext <;> simp [denom] <;> grind
  rw [k,t]
  apply Bridge.ext <;> simp <;> grind

theorem realPhi (s : u.im=0) : (phi c u).im=0 := by
  simp only [phi,Pole.quot,denom,addRe,addIm,mulRe,mulIm,realRe,realIm,s]
  grind

theorem denomPos (h : norm c<1) (x : mag u≤1) : 0<(denom c u).re := by
  have p := (coordinates (real c*u)).1.1
  have a := cprod (le_refl (mag (real c))) x
  unfold norm at h
  rw [denom,addRe,realRe]
  grind

theorem phiMono (h : norm c<1) (x : mag u≤1) (y : mag v≤1)
    (a : u.im=0) (b : v.im=0) (e : u.re≤v.re) : (phi c u).re≤(phi c v).re := by
  have t := congrArg C.re (phiCross h x y)
  have i : (denom c u).im=0 := by simp [denom,a];grind
  have j : (denom c v).im=0 := by simp [denom,b];grind
  simp only [mulRe,mulIm,subRe,subIm,i,j,realRe,realIm] at t
  have k := mul_le_mul_of_nonneg_left e (le_of_lt (cSquare h))
  apply (mul_le_mul_iff_of_pos_right (mul_pos (denomPos h x) (denomPos h y))).mp
  grind
#print axioms phiMono
end Optical
