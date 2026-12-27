import OpticAttenuate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def load (z U : C R) := Pole.quot (z-U) (z+U)
def dot (u v : C R) := u.re*v.re+u.im*v.im
theorem strictSq (a : mag u^2<mag v^2) : mag u<mag v := by
  by_cases h : mag u<mag v
  · exact h
  have := powWeak (magNN v) (show mag v≤mag u by grind) 2
  grind
theorem loadGap (t : 0<dot z U) : mag (z-U)<mag (z+U) := by
  apply strictSq
  rw [magSq,magSq]
  unfold dot at t
  simp only [subRe,subIm,addRe,addIm]
  grind
theorem loadDisk (t : 0<dot z U) : mag (load z U)<1 := by
  have l := loadGap t
  have p := lt_of_le_of_lt (magNN _) l
  apply (mul_lt_mul_iff_of_pos_right p).mp
  rw [load,Pole.magQuot p,Semiring.one_mul]
  exact l
theorem loadEnergy (p : 0<z.re) (l : 1≤mag z) (a : 0<x) (b : 0≤y) :
    mag (load z (real x+(z*z-real 1)*real y))<1 := by
  apply loadDisk
  have u := powWeak zero_le_one l 2
  rw [magSq] at u
  have v := mul_nonneg (mul_nonneg (le_of_lt p) b) (show 0≤z.re^2+z.im^2-1 by grind)
  have := mul_pos p a
  unfold dot
  simp only [addRe,addIm,mulRe,mulIm,subRe,subIm,realRe,realIm]
  grind

theorem phiInterior (h : norm c<1) (x : mag u<1) : mag (phi c u)<1 := by
  apply (mul_lt_mul_iff_of_pos_right (dPos h (le_of_lt x))).mp
  rw [←magMul,phiEq h (le_of_lt x),Semiring.one_mul]
  apply strictSq
  have v := mul_pos (show 0<1-mag u by grind) (show 0<1+mag u by have := magNN u;grind)
  have e := mul_pos (cSquare h) (show 0<1-(mag u)^2 by grind)
  rw [magSq] at e
  rw [magSq,magSq]
  simp only [denom,addRe,addIm,mulRe,mulIm,realRe,realIm]
  grind

theorem Stage.Good.interior {f : Stage R} (p : f.Good n) (l : mag z≤1) (k : Nat) (a : mag u<1) :
    mag (f.path k z u)<1 := by
  induction k generalizing f with
  | zero => exact a
  | succ k ih =>
    have t := mul_le_mul_of_nonneg_right l (magNN (f.next.path k z u))
    rw [Stage.path]
    apply phiInterior p.tiny
    rw [magMul];have := ih p.step;grind
#print axioms loadEnergy
end Optical
