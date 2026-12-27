import OpticAnchor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
variable {q : R}
theorem Anchor.jump (p : Anchor a r l b) (u : Anchor (a*transmit c q) q L B)
    (e : r*(1+c*q)=c+q) (h : norm c<1) : (1+c)*l=(1-c)*L ∧ (1+c)*b=(1-c)*B := by
  have i := u.small
  have j := normSides c
  have k : 0<1+c*q := by
    have := mul_nonneg (show 0≤1+c by grind) (show 0≤1+q by grind)
    have := mul_nonneg (show 0≤1-c by grind) (show 0≤1-q by grind)
    have := mul_nonneg (show 0≤1+c by grind) (show 0≤1+2*q by grind)
    have := mul_nonneg (show 0≤1-c by grind) (show 0≤1-2*q by grind)
    grind
  have t : (1+c)*(1+q)=(1+r)*(1+c*q) := by grind
  have w : (1-c)*(1-q)=(1-r)*(1+c*q) := by grind
  constructor
  · apply cancelRight (show 0<1+q by grind)
    rw [show (1+c)*l*(1+q)=l*((1+c)*(1+q)) by grind,t,←Semiring.mul_assoc,p.slope,←w,
      Semiring.mul_assoc (a:=1-c),u.slope]
  have m : transmit c q*(1+c*q)^2=1-c^2 := by
    have := square k
    rw [transmit,Semiring.mul_assoc,Field.inv_mul_cancel (by intro y;rw [y] at this; grind),Semiring.mul_one]
  have d : (1+c)*(a*transmit c q*(1+q)^2)=(1-c)*(a*(1+r)^2) := by
    apply cancelRight (square k)
    rw [show (1+c)*(a*transmit c q*(1+q)^2)*(1+c*q)^2 =
      (1+c)*a*(1+q)^2*(transmit c q*(1+c*q)^2) by grind,m,
      show (1-c)*(a*(1+r)^2)*(1+c*q)^2=(1-c)*a*((1+r)*(1+c*q))^2 by grind,←t]
    grind
  apply cancelRight (mul_pos u.pos (square (show 0<1+q by grind)))
  rw [show (1+c)*b*(a*transmit c q*(1+q)^2)=b*((1+c)*(a*transmit c q*(1+q)^2)) by grind,d,
    Semiring.mul_assoc (a:=1-c),u.scale,show b*((1-c)*(a*(1+r)^2))=(1-c)*(b*(a*(1+r)^2)) by grind,p.scale]
theorem Stage.Good.anchorLaw {f : Stage R} (p : f.Good n) (i : 0≤y) (j : y≤1) :
    f.rate n y*(1+f.coeff*(y*f.next.rate n y))=f.coeff+y*f.next.rate n y := by
  have l : mag (real y)≤1 := by rw [magReal i];exact j
  have h := cprod l (p.step.unitR l)
  have e := phiEq p.tiny (u:=real y*f.next.reflect n (real y)) (by grind)
  rw [←p.law l] at e
  have d := congrArg C.re e
  simp only [mulRe,mulIm,denom,addRe,addIm,realRe,realIm,realR] at d
  unfold Stage.rate;grind
#print axioms Anchor.jump
end Optical
