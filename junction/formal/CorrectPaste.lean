import CorrectSegments
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol
variable {f g u v : R → R} {x y z a b r c : R} {X Y : R → Jet R}
noncomputable def paste (b : R) (f g : R → R) (x : R) : R := by
  classical
  exact if x ≤ b then f x else g x

theorem pasteD (h : Short.D f g) (k : Short.D u v)
    (p : f b=u b) (q : g b=v b) : Short.D (paste b f u) (paste b g v) := by
  classical
  apply Short.D.ofJet
  intro x l
  obtain ⟨s,i,w,j,e⟩ := h.jet x l
  obtain ⟨t,i',w',j',e'⟩ := k.jet x l
  by_cases m : x<b
  · obtain ⟨d,dp,ds,db⟩ := smaller i (show 0<b-x by grind)
    refine ⟨d,dp,w,j,fun r a h g => ?_⟩
    unfold paste
    rw [if_pos (show x+r≤b by grind),if_pos (show x≤b by grind),if_pos (show x≤b by grind)]
    exact e r (by grind) (by grind) g
  by_cases n : b<x
  · obtain ⟨d,dp,ds,db⟩ := smaller i' (show 0<x-b by grind)
    refine ⟨d,dp,w',j',fun r a h g => ?_⟩
    unfold paste
    rw [if_neg (show ¬x+r≤b by grind),if_neg (show ¬x≤b by grind),if_neg (show ¬x≤b by grind)]
    exact e' r (by grind) (by grind) g
  have hx : x=b := by grind
  subst x
  obtain ⟨d,dp,ds,db⟩ := smaller i i'
  refine ⟨d,dp,fun y z => if b+z≤b then w y z else w' y z,?_,?_⟩
  · obtain ⟨A,ap,r⟩ := j
    obtain ⟨B,bp,t⟩ := j'
    refine ⟨A+B,by grind,fun y z a c d e => ?_⟩
    have := r y z a c d e
    have := t y z a c d e
    dsimp only
    split <;> grind
  intro r a c l
  unfold paste
  simp only [if_pos (le_refl b)]
  by_cases h : b+r≤b
  · simp only [if_pos h]; exact e r (by grind) (by grind) l
  simp only [if_neg h,p,q]
  exact e' r (by grind) (by grind) l

def fixed (c : R) : R → Jet R := fun _ => ⟨c,0,0⟩
theorem fixedC (c : R) : Curve (fixed c) := ⟨Short.D.const _,Short.D.const _⟩
def scale (c : R) (X : R → Jet R) := fun x => times (fixed c x) (X x)
theorem scaleC (c : R) (h : Curve X) : Curve (scale c X) := (fixedC c).mul h

theorem positiveTail (b : R) (j : Jet R) (p : 0<j.v) :
    ∃ X : R → Jet R, Curve X ∧ (X b).v=j.v ∧ (X b).d=j.d ∧ (X b).dd=j.dd ∧
        ∀ x, b<x → 0 < (X x).v := by
  have l : 0<2*j.v := by grind
  let A := (2*j.v)⁻¹*j.d
  let B := (4*j.v)⁻¹*(j.dd-2*j.v*A^2)
  have ea : 2*j.v*A=j.d := by unfold A;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)];grind
  have eb : 4*j.v*B=j.dd-2*j.v*A^2 := by unfold B;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)];grind
  have u := clock.add (fixedC (-b))
  have w := u.mul u
  have v := ((fixedC 1).add (scaleC A u)).add (scaleC B w)
  refine ⟨_,(scaleC j.v (v.mul v)).add (w.mul w),?_,?_,?_,?_⟩
  · simp only [scale,fixed,rate,times,YLow.add];grind
  · simp only [scale,fixed,rate,times,YLow.add];grind
  · simp only [scale,fixed,rate,times,YLow.add];grind
  intro x h
  simp only [scale,fixed,rate,times,YLow.add]
  have t : 0<x+ -b := by grind
  have y := mul_pos t t
  have := mul_pos y y
  have := mul_nonneg (le_of_lt p) (sq_nonneg (a:=1+A*(x+ -b)+B*((x+ -b)*(x+ -b))))
  grind
#print axioms positiveTail
#print axioms pasteD
end Correct
