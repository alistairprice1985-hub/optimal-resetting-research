import CorrectSlope
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol Short.RI
variable {b c x y L K : R} {f g h w : R → R}
open Short.Angle
theorem through (hc : CompleteUnit R) (s : Density 1 w) (hb : 0≤b) (hl : 0<c) (unit : b+c=1) :
    b^2*c^2 ≤ 3*(b*c*Short.Angle.cost w 1-weight w b c) := by
  have ib : Inside 1 b := ⟨hb,by grind⟩
  have z := regSuffix s hb unit
  obtain ⟨d,q,k,_⟩ := primitives hc zero_le_one s
  obtain ⟨e,r,n,i⟩ := primitives hc (le_of_lt hl) z
  have t := mul_le_mul_of_nonneg_right
    (edgeRise hc hb (d.restrict ib.2) (q.restrict ib.2) (by
      intro x l
      have := mul_le_mul_of_nonneg_right (s.floor x ⟨l.1,le_trans l.2 ib.2⟩) l.1
      simp only [wt,mono,Semiring.pow_succ,Semiring.pow_zero];grind) k)
    (sq_nonneg (a:=c))
  have l : b+c ≤ 1 := by grind
  have F := ((((d.shift hc hb l).scale hc (b*c)).minus (e.scale hc b) hc).minus
      (Pr.affine hc c (b*c*Short.Angle.cost w b) (c*Short.Angle.cost w b)) hc)
  have G := ((((q.shift hc hb l).scale hc (b*c)).minus (r.scale hc b) hc).minus
      (Pr.const hc (c*Short.Angle.cost w b)) hc)
  have j := cubicRise (K:=b^2) hc (le_of_lt hl) F G (by
    intro x l
    have v := s.floor (b+x) ⟨by have := l.1;grind,by have := l.2;grind⟩
    have := mul_le_mul_of_nonneg_right v
      (mul_nonneg (sq_nonneg (a:=b)) (show 0≤c-x by have := l.2;grind))
    simp only [wt,mono,Semiring.pow_succ,Semiring.pow_zero]
    rw [show c=1-b by grind] at this ⊢
    grind)
  rw [unit,n,i,Semiring.add_zero] at j
  unfold weight Short.Angle.right
  rw [show b=1-c by grind] at t j ⊢
  grind

#print axioms through
end Correct
