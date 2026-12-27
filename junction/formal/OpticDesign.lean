import OpticBuild
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def reference (f : Stage R) (n : Nat) (y : R) := (gain (f.reflect n (real y))).re
theorem Stage.Good.referenceEq {f : Stage R} (p : f.Good n) (i : 0≤y) (j : y≤1) :
    reference f n y*(1+f.rate n y)=1-f.rate n y := by
  have m := p.tinyR (u:=real y) (by rw [magReal i];exact j)
  exact gainR (realR _ _ _) (by grind)
def amp (p : Nat → R) (d : R) := d*(1+p 0)
def Ordered (p : Nat → R) (n : Nat) (d y : R) (k : Nat) (js : List (Tile R)) :=
  let f := grid p n
  js.length=k ∧ Layout f (reference f n y) (amp p d)⁻¹
    (reference (f.exit k) n y) (density p n d y k)⁻¹ js
namespace Plan
variable (m : Plan p n d y)
include m
theorem ampPos : 0<amp p d := by have := m.normBound;unfold amp;grind
theorem startAnchor :
    Anchor (1*first p n d y) ((grid p n).rate n y) (reference (grid p n) n y) (amp p d)⁻¹ := by
  have v := m.good.rateCap (le_of_lt m.yp) m.yc
  rw [Semiring.one_mul]
  refine ⟨m.start.pos,v,m.good.referenceEq (le_of_lt m.yp) m.yc,?_⟩
  have h := square (show 0<1+(grid p n).rate n y by grind)
  rw [first,wave,Semiring.mul_assoc (a:=d*(1+p 0)),Field.inv_mul_cancel (by intro z;rw [z] at h;grind),
    Semiring.mul_one]
  exact Field.inv_mul_cancel (by have := m.ampPos;grind)
theorem design (hc : CompleteUnit R) (l : 1≤t) (e : t*y=1) (k : Nat) :
    ∃ js : List (Tile R), Ordered p n d y k js ∧ (∀ J ∈ js, Calibrated J y) ∧
      Range js (y^k) 1 ∧ t^k-1≤8*width js ∧ width js≤t^k-1 := by
  obtain ⟨js,L,B,len,c,H,r,w,i,j⟩ := m.good.build hc m.yp m.yc m.start l e zero_lt_one m.startAnchor k
  rw [Semiring.one_mul] at r w j
  have a := m.length l e k
  have u := m.good.advanced k
  have v := u.rateCap (le_of_lt m.yp) m.yc
  have b : L=reference ((grid p n).exit k) n y := by
    apply cancelRight (show 0<1+((grid p n).exit k).rate n y by grind)
    rw [i,u.referenceEq (le_of_lt m.yp) m.yc]
  have h : B=(density p n d y k)⁻¹ := by
    apply cancelRight (m.endCap k).1
    rw [Field.inv_mul_cancel (by have := (m.endCap k).1;grind)]
    exact j
  rw [b,h] at H
  exact ⟨js,⟨len,H⟩,c,r,by rw [w];exact a.1,by rw [w];exact a.2⟩
end Plan
#print axioms Plan.design
end Optical
