import CorrectPaste
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
open Short.RI Short.Vol
variable {X : R → Jet R}
theorem extendPositive (c : Curve X) (l : 0 ≤ b) (p : ∀ r, 0 ≤ r → r ≤ b → 0 < (X r).v) :
    ∃ L Y, b<L ∧ Curve Y ∧ (∀ r, 0 ≤ r → 0 < (Y r).v) ∧
      ∀ r, 0 ≤ r → r<L → (Y r).v=(X r).v := by
  obtain ⟨s,K,i,j,e⟩ := localBound c.diff l
  have v := p b l (le_refl _)
  obtain ⟨d,dp,ds,dk⟩ := smaller i (mul_pos v (inv_pos_iff.mpr j))
  have q := (lt_mul_inv_iff_mul_lt _ _ j).mp dk
  have f (r : R) (hr : 0 ≤ r) (u : r ≤ b+d) : 0 < (X r).v := by
    by_cases h : r≤b
    · exact p r hr h
    have := (e d (le_of_lt dp) ds r hr (by grind) u).1
    grind
  obtain ⟨A,ca,z,m,n⟩ := positiveTail (b+d) (X (b+d)) (f _ (by grind) (le_refl _))
  let Y := fun r => (⟨paste (b+d) (val X) (val A) r,
    paste (b+d) (grad X) (grad A) r,paste (b+d) (fun x => (X x).dd)
    (fun x => (A x).dd) r⟩ : Jet R)
  refine ⟨b+d,Y,by grind,⟨pasteD c.diff ca.diff z.symm m.symm,
    pasteD c.twice ca.twice m.symm n.1.symm⟩,?_,?_⟩
  · intro r hr
    simp only [Y,paste,val]
    split
    · exact f r hr (by assumption)
    exact n.2 r (by grind)
  intro r hr u
  simp only [Y,paste,val,if_pos (le_of_lt u)]

theorem quotient (c : Curve T) (j : Curve G) (k : Curve Y) (l : 0 ≤ b)
    (p : ∀ r, 0 ≤ r → r ≤ b → 0 < den T y r) (B : R) :
    ∃ J : R → Jet R, Curve J ∧ ∃ L, b<L ∧ ∀ r, 0 ≤ r → r<L →
      0 < den T y r ∧ (J r).v*den T y r=y*num G Y B r := by
  have m := (fixedC 1).add (scaleC (-y) c)
  obtain ⟨L,A,bl,i,u,w⟩ := extendPositive m l (by
    intro r a e
    have := p r a e
    simp only [YLow.add,scale,times,fixed,den] at *
    grind)
  have v := ((clock.mul j).add (scaleC B k))
  refine ⟨_,(scaleC y v).mul (Short.RI.reciprocalCurve i u),L,bl,?_⟩
  intro r a e
  have z : (A r).v=den T y r := by
    rw [w r a e]
    simp only [YLow.add,scale,times,fixed,den];grind
  have h := u r a
  have q := Field.inv_mul_cancel (a:=(A r).v) (by grind)
  rw [←z]
  refine ⟨h,?_⟩
  simp only [YLow.add,scale,times,fixed,rate,Short.RI.reciprocal,num]
  rw [Semiring.mul_assoc,q,Semiring.mul_one]
#print axioms quotient
end Correct
