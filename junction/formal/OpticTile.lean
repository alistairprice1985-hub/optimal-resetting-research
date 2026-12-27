import OpticCalibrate
import OpticInterface
import OpticRange
import OpticLayout
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol
def Calibrated (J : Tile R) (y : R) :=
  Reg J.len J.σ ∧ (∀ x, Inside J.len x → 0<J.σ x) ∧
  ∀ E : R → R, Switch.BM.Exponential E → E (-2*I J.σ J.len)=y
variable {q : R}
theorem distScale (p : 0<x) (a q t : R) :
    x*dist (x*a) q t=dist a q t := by
  rw [dist,dist,show 2*(x*a)*(1+q)*(1+t*q)=x*(2*a*(1+q)*(1+t*q)) by grind,
    Field.inv_mul x,show ∀ v : R,x*((t-1)*(x⁻¹*v))=x*x⁻¹*((t-1)*v) by intro v;grind,
    Field.mul_inv_cancel (by grind),Semiring.one_mul]
theorem Stage.Good.sectionTile {f : Stage R} (p : f.Good n) (hc : CompleteUnit R) (i : 0<y) (j : y≤1)
    (m : Forward a (f.budget n)) (h : 1≤t) (e : t*y=1) (xp : 0<x)
    (s : Anchor (x*a) (f.rate n y) l b) :
    ∃ J : Tile R, Calibrated J y ∧ Profile J.len J.σ J.b J.ρ ∧
      (1+f.coeff)*l=(1-f.coeff)*J.b 0 ∧ (1+f.coeff)*b=(1-f.coeff)*J.ρ 0 ∧
      Anchor (x*y*(f.advance n y a)) (f.next.rate n y) (J.b J.len) (J.ρ J.len) ∧
      x*J.len=dist (f.advance n y a) (y*f.next.rate n y) t ∧
      ∀ r : R,0≤r → r≤J.len → x*y≤2*J.σ r ∧ J.σ r≤4*x := by
  have nn := le_of_lt i
  have v := p.push nn j m
  let A := f.advance n y a
  let q := y*f.next.rate n y
  have cap := p.step.mixCap nn j nn j
  have endq : t*q=f.next.rate n y := by unfold q;rw [←Semiring.mul_assoc,e,Semiring.one_mul]
  have cap' : -1≤512*(t*q) ∧ 512*(t*q)≤1 := by rw [endq];exact p.step.rateCap nn j
  let L := (1-q)*(1+q)⁻¹
  let B := (x*A*(1+q)^2)⁻¹
  have u : Anchor (x*A) q L B := Anchor.make (mul_pos xp v.pos) cap
  have r : Anchor (x*a*transmit f.coeff q) q L B := by rw [Semiring.mul_assoc];exact u
  have jump := s.jump r (p.anchorLaw nn j) p.tiny
  let c := curve (x*A) q
  let J : Tile R := ⟨dist (x*A) q t,fun z => (reciprocal L B c z)⁻¹,
    slope L c,reciprocal L B c⟩
  have w : t⁻¹=y := by apply cancelRight (show 0<t by grind);rw [Field.inv_mul_cancel (by grind)];grind
  refine ⟨J,?_,u.profile hc cap' h,?_,?_,?_,distScale xp A q t,?_⟩
  · obtain ⟨E,g⟩ := Switch.BM.existsExp hc
    have b0 := u.timed hc cap' h g
    exact ⟨b0.1,b0.2.1,fun _ de => Eq.trans (u.timed hc cap' h de).2.2 w⟩
  · change (1+f.coeff)*l=(1-f.coeff)*slope L c 0
    unfold slope;grind
  · change (1+f.coeff)*b=(1-f.coeff)*reciprocal L B c 0
    unfold reciprocal;grind
  · have m := u.endState cap' h
    rw [endq,w,show x*A*y=x*y*A by grind] at m
    exact m
  intro z g d
  have n := arcBounds u xp v cap' h g d
  rw [w] at n
  exact n
#print axioms Stage.Good.sectionTile
end Optical
