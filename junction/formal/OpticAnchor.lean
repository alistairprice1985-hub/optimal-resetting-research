import OpticCell
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
structure Anchor (a q l b : R) : Prop where
  pos : 0<a
  small : -1≤512*q ∧ 512*q≤1
  slope : l*(1+q)=1-q
  scale : b*(a*(1+q)^2)=1
theorem cancelRight (p : 0<x) (h : a*x=b*x) : a=b :=
  le_antisymm ((mul_le_mul_iff_of_pos_right p).mp (by grind)) ((mul_le_mul_iff_of_pos_right p).mp (by grind))
namespace Anchor
variable {q : R}
theorem make (p : 0<a) (h : -1≤512*q ∧ 512*q≤1) :
    Anchor a q ((1-q)*(1+q)⁻¹) ((a*(1+q)^2)⁻¹) := by
  have c := mul_pos p (square (show 0<1+q by grind))
  refine ⟨p,h,?_,Field.inv_mul_cancel (by grind)⟩
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
theorem lp (p : Anchor a q l b) : 0≤l := by
  have h := p.small
  apply (mul_le_mul_iff_of_pos_right (show 0<1+q by grind)).mp
  rw [p.slope];grind
theorem bp (p : Anchor a q l b) : 0<b := by
  have h := p.small
  apply (mul_lt_mul_iff_of_pos_right (mul_pos p.pos (square (show 0<1+q by grind)))).mp
  rw [p.scale];grind
theorem invariant (p : Anchor a q l b) : -4*a*q*b=l^2-1 := by
  have h := p.small
  have s := congrArg (fun t => t^2) p.slope
  have e := congrArg (fun t => -4*q*t) p.scale
  dsimp only at s e
  apply cancelRight (square (show 0<1+q by grind));grind
theorem step (p : Anchor a q l b) (small : -1≤512*(t*q) ∧ 512*(t*q)≤1) (h : 1≤t) :
    Anchor (a*t⁻¹) (t*q) (l-4*a*q*dist a q t) (b+dist a q t*(l+(l-4*a*q*dist a q t))) := by
  have i := p.small
  have e : 0<2*a*(1+q)*(1+t*q) := mul_pos (mul_pos (by have := p.pos;grind) (by grind)) (by grind)
  have w : dist a q t*(2*a*(1+q)*(1+t*q))=t-1 := by
    rw [dist,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have z := Field.inv_mul_cancel (a:=t) (by grind)
  let s := l-4*a*q*dist a q t
  have r : s*(1+t*q)=1-t*q := by
    have d := congrArg (fun x => x*(1+t*q)) p.slope
    have k := congrArg (fun x => -2*q*x) w
    dsimp only at d k
    apply cancelRight (show 0<1+q by grind)
    unfold s;grind
  refine ⟨?_,small,r,?_⟩
  · apply (mul_lt_mul_iff_of_pos_right (show 0<t by grind)).mp
    rw [Semiring.mul_assoc,z];have := p.pos;grind
  have g : (l+s)*(1+q)*(1+t*q)=2*(1-t*q^2) := by
    rw [show (l+s)*(1+q)*(1+t*q)=l*(1+q)*(1+t*q)+s*(1+t*q)*(1+q) by grind,p.slope,r]
    grind
  have d : (b+dist a q t*(l+s))*(a*(1+t*q)^2)*(1+q)^2=t*(1+q)^2 := by
    rw [show (b+dist a q t*(l+s))*(a*(1+t*q)^2)*(1+q)^2 =
      b*(a*(1+q)^2)*(1+t*q)^2+dist a q t*(a*(1+q)*(1+t*q))*((l+s)*(1+q)*(1+t*q)) by grind,p.scale,g]
    rw [show dist a q t*(a*(1+q)*(1+t*q))*(2*(1-t*q^2))=dist a q t*(2*a*(1+q)*(1+t*q))*(1-t*q^2) by grind,w]
    grind
  have e := congrArg (fun x => t⁻¹*x) d
  dsimp only at e
  rw [show t⁻¹*(t*(1+q)^2)=t⁻¹*t*(1+q)^2 by grind,z] at e
  unfold s at e
  apply cancelRight (square (show 0<1+q by grind))
  grind
end Anchor
#print axioms Anchor.step
end Optical
