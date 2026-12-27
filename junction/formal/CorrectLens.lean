import CorrectFastPath
import RegGlue
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
open Short.Vol
variable {N S O H : R → R → R} {Q : R → Jet R}
variable {a : R} {σ : Density 1 w} {hc : CompleteUnit R} {A : Nat → R}
theorem splitGain (h : CompleteUnit R) (d : Density 1 w) (bp : 0<b) (cp : 0<c) (l : b+c=1)
    (p : Path b c (Short.RI.kernel h d) (Short.RI.kernel h (regSuffix d (le_of_lt bp) l)) N S O H)
    (z : Matches b c N S H P X Y U) (f : PathParts b c c P X Y U W A) :
    (X 0).v=1 ∧ (Y 0).v=c ∧ b*c ≤ 3*((X 0).d-A 1*(X 0).v) ∧
    b^2*c ≤ 3*((Y 0).d-A 1*(Y 0).v) := by
  obtain ⟨i,j,k,m,n,u⟩ := Short.Angle.initial h p z
  have t : b*c*A 1=Short.Angle.weight w b c := (Raw.start f z.factors.w).2.symm.trans u
  have r : (X 0).d=Short.Angle.cost w 1 := j
  have s : (Y 0).d=Short.Angle.base w b*c+Short.Angle.right w b c := m
  refine ⟨i,k,?_,?_⟩
  · have e := through h d (le_of_lt bp) cp l
    rw [←t,←r] at e
    apply YLow.cancel (mul_pos bp cp)
    rw [i]
    grind
  have e := mul_le_mul_of_nonneg_right (vertical h d (show Inside 1 b from ⟨le_of_lt bp,by grind⟩))
    (le_of_lt cp)
  unfold Short.Angle.weight at t
  apply YLow.cancel bp
  rw [k,s]
  grind

structure Lens (b c : R) (P X Y U W : R → Jet R) (A : Nat → R) (k : R) : Prop where
  part : PathParts b c k P X Y U W A
  uf : PathFactor U
  xf : Fast X
  yf : Fast Y
  other : A 1*(Y 0).v ≤ (Y 0).d
  slope : b^2*c ≤ 3*((X 0).d-A 1*(X 0).v)
  j : (X 0).v ≤ 1
  split : b+c=1
  side : k=1 ∨ k=c
  am : b^2+c^2≤6*A 1
  wm : 1≤360*A 2

theorem inspect (h : CompleteUnit R) (d : Density 1 w) (bp : 0<b) (cp : 0<c) (l : b+c=1)
    (p : Path b c (Short.RI.kernel h d) (Short.RI.kernel h (regSuffix d (le_of_lt bp) l)) N S O H)
    (z : Matches b c N S H P X Y U) :
    ∃ W A, Lens b c P X Y U W A c ∧ Lens b c P Y X U W A 1 := by
  obtain ⟨W,A,f,g,i,j,_⟩ := fromPath h bp p z
  obtain ⟨x,y,s,t⟩ := splitGain h d bp cp l p z f
  obtain ⟨u,v⟩ := fastBoth h p z
  have bc := mul_pos bp cp
  have a : b^2*c ≤ b*c := by
    have := mul_le_mul_of_nonneg_right (show b≤1 by grind) (le_of_lt bc);grind
  have := mul_pos bp bc
  exact ⟨W,A,⟨f,z.factors.w,u,v,by grind,le_trans a s,by grind,l,Or.inr rfl,i,j⟩,
    ⟨g,z.factors.w,v,u,by grind,t,by grind,l,Or.inl rfl,i,j⟩⟩
#print axioms inspect
end Correct
