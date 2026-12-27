import OpticPoly
import CorrectTrace
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Correct.Barrier Short.Vol Short.RI
variable {K : R} {f g w : R → R}
theorem tailFloor (p : Trace w L K r f g) (bp : 0<b) (len : b≤L)
    (lp : 1≤l) (mass : ∀ x,0<x → x<L → b^2*(w x*r)=1024*(l^2-1)) :
    8*(l-1)≤b*(-g 0) := by
  have k : 0<16*(l+1) := by grind
  let t := (16*(l+1))⁻¹*b
  have q : 16*(l+1)*t=b := by rw [show 16*(l+1)*t=16*(l+1)*(16*(l+1))⁻¹*b by unfold t;grind,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have tp : 0<t := (mul_lt_mul_iff_of_pos_left k).mp (by grind)
  have tl : t≤L := by have := mul_le_mul_of_nonneg_right lp (le_of_lt tp);grind
  by_cases big : 8*(l-1)≤b*(-g 0)
  · exact big
  have a := (p.dec (le_refl _) (le_of_lt tp) tl).1
  rw [p.origin] at a
  have gt : -1≤2*(t*g 0) := by
    apply (mul_le_mul_iff_of_pos_left k).mp
    rw [show 16*(l+1)*(2*(t*g 0))=(16*(l+1)*t)*(2*g 0) by grind,q]
    grind
  have t2 : 1≤2*f t := by grind
  obtain ⟨u,j,v⟩ := p.edge.second
  have bp2 : 0<b^2 := square bp
  have h := Correct.Barrier.riseOpen p.d.complete
    ((j.scale p.d.complete (2*b^2)).minus ((Short.RI.Pr.ident (L:=L) p.d.complete).scale p.d.complete (1024*(l^2-1))) p.d.complete)
    (le_refl 0) (le_of_lt tp) tl (by
      intro x hx xt
      have inside : Inside L x := ⟨by grind,by grind⟩
      have z := p.down (le_of_lt hx) (le_of_lt xt) tl
      have m := mass x hx (by grind)
      have nn : 0≤1024*(l^2-1) := by
        have := mul_nonneg (show 0≤l-1 by grind) (show 0≤l+1 by grind);grind
      have d := mul_le_mul_of_nonneg_left (show 1≤2*f x by grind) nn
      rw [←m] at d
      rw [v x inside];grind)
  have e := p.neg (x:=t) ⟨le_of_lt tp,tl⟩
  have z := mul_nonneg (le_of_lt bp2) (show 0≤ -g t by grind)
  have y := congrArg (fun u => u*(l-1)) q
  dsimp only at y
  have w := mul_nonneg (le_of_lt bp) (show 0≤l-1 by grind)
  exact (mul_le_mul_iff_of_pos_left bp).mp (by grind)
#print axioms tailFloor
end Optical
