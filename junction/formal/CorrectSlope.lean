import CorrectParts
import RegShift
import RegBasis
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol Short.RI
variable {b c x y L K : R} {f g h w : R → R}
theorem cubicRise (hc : CompleteUnit R) (l : 0 ≤ L)
    (d : Pr L f g) (q : Pr L g h)
    (k : ∀ t, Inside L t → K*(L-t) ≤ h t) :
    3*L*g 0+K*L^3 ≤ 3*(f L-f 0) := by
  have u := Pr.ident (L:=L) hc
  have v := u.product u hc
  have w := v.product u hc
  have j := ((q.scale hc 2).minus (u.scale hc (2*K*L)) hc).plus (v.scale hc K) hc
  have p (t : R) (a : 0 ≤ t) (b : t ≤ L) :
      2*g 0+2*K*L*t-K*t^2 ≤ 2*g t := by
    have e := rise hc j (le_refl _) a b (by
      intro z i m
      have := k z ⟨i,le_trans m b⟩
      unfold flux;grind)
    grind
  have r := (((d.scale hc 6).minus (u.scale hc (6*g 0)) hc).minus (v.scale hc (3*K*L)) hc).plus
     (w.scale hc K) hc
  have e := rise hc r (le_refl _) l (le_refl _) (by
    intro t i j
    have := p t i j
    unfold flux;grind)
  grind

theorem edgeRise (hc : CompleteUnit R) (l : 0 ≤ L) (d : Pr L f g) (q : Pr L g h)
    (k : ∀ t, Inside L t → t ≤ h t) (i : f 0=0) :
    L^3 ≤ 3*(L*g L-f L) := by
  have u := Pr.ident (L:=L) hc
  have v := (u.product u hc).product u hc
  have r := ((((u.product q hc).minus d hc).scale hc 3).minus v hc)
  have y := rise hc r (le_refl _) l (le_refl _) (by
    intro t i j
    have := mul_le_mul_of_nonneg_left (k t ⟨i,j⟩) i
    unfold flux; grind)
  grind

noncomputable def gradI (w : R → R) := I (wt w (mono 1))
theorem primitives (hc : CompleteUnit R) (l : 0 ≤ L) (d : Density L w) :
    Pr L (Short.Angle.cost w) (gradI w) ∧ Pr L (gradI w) (wt w (mono 1)) ∧
    Short.Angle.cost w 0=0 ∧ gradI w 0=0 := by
  have h : Reg L (wt w (mono 1)) :=
    (Short.RI.kernel hc d).closed ((Short.RI.kernel hc d).I.poly 1)
  have r := Pr.primitive h hc
  exact ⟨Pr.primitive (r.reg hc) hc,r,(r.reg hc).zero hc l,h.zero hc l⟩

theorem vertical (hc : CompleteUnit R) (d : Density 1 w) (hb : Inside 1 b) :
    b^3 ≤ 3*(b*Short.Angle.base w b-Short.Angle.cost w b) := by
  obtain ⟨i,j,k,l⟩ := primitives hc zero_le_one d
  have h : Reg 1 (wt w (mono 0)) :=
    (Short.RI.kernel hc d).closed ((Short.RI.kernel hc d).I.poly 0)
  have r := Pr.primitive h hc
  have e := Pr.primitive (r.reg hc) hc
  have m := ((e.scale hc b).minus i hc).restrict hb.2
  have n := ((r.scale hc b).minus j hc).restrict hb.2
  have o := cubicRise (K:=1) hc hb.1 m n (by
    intro t z
    have := mul_le_mul_of_nonneg_left (d.floor t ⟨z.1,le_trans z.2 hb.2⟩)
      (show 0 ≤ b-t by have := z.2;grind)
    simp only [wt,mono,Semiring.pow_succ,Semiring.pow_zero];grind)
  rw [h.zero hc zero_le_one,(r.reg hc).zero hc zero_le_one,k,l] at o
  unfold Short.Angle.base
  grind
#print axioms vertical
end Correct
