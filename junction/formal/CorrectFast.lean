import CorrectGap
import CorrectThrough
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
variable {A : Nat → R} {F G : R → Jet R} {s : Segment w L K} {t : Segment v M K}
def Fast (X : R → Jet R) := ∀ r, 384 ≤ r → (X r).v≤r*(X r).d

theorem fast (hc : CompleteUnit R) (p : Realizes A X) (q : A 0 ≤ 2000*A 2) : Fast X := by
  intro x h
  have h2 := p.second
  have j (t : R) (l : 0≤t) : 2*A 2 ≤ (X t).dd := by
    have := h2.low l
    simp only [delta,Semiring.natCast_succ,Semiring.natCast_zero] at this
    grind
  have z := (((Short.D.id.mul p.curve.twice).sub p.curve.diff).sub
    ((Short.D.const (A 2)).mul (Short.D.id.mul Short.D.id)))
  have m := monotone hc z (a:=0) (le_refl _) (show 0 ≤ x by grind) (by
    intro t i _
    have := mul_le_mul_of_nonneg_left (j _ (le_of_lt i)) (le_of_lt i)
    grind)
  have u := p.at0.1
  have a := (p.signs 0 (le_refl _)).2.1
  have b := mul_nonneg (show 0≤x-384 by grind) (show 0≤x+384 by grind)
  have := mul_nonneg (show 0≤A 2 by grind) (show 0≤x^2-2000 by grind)
  grind

theorem fastTransfer (hc : CompleteUnit R) (p : Entire A)
    (g : Represents A (fun r => (Y r).v)) (c : Curve Y) (q : A 0 ≤ 2000*A 2) : Fast Y := by
  obtain ⟨X,l⟩ := p.realize hc
  have e (x : R) (h : 0≤x) : (Y x).v=(X x).v :=
    le_antisymm ((g x h).2 _ (l.val x h).1) ((l.val x h).2 _ (g x h).1)
  intro r j
  have a : 0≤r := by grind
  have u := jetEq (c.diff.sub l.curve.diff) a (show r<r+1 by grind)
    (fun x i _ => by rw [e x i];grind)
  have := fast hc l q r j
  rw [e r a];grind

theorem rateGain (m : Solver s) (h : 0 ≤ r) : 0 ≤ (m.model.X r).v+r*(m.model.X r).d := by
  have := m.model.base r h (m.model.f r)
  have := m.model.a.nonneg (m.model.f r)
  simp only [Short.Green.Arm.X,Short.Green.Arm.rho,Short.Green.Arm.loss]
  grind

theorem anchor (hc : CompleteUnit R) (m : Solver s) (n : Solver t)
    (p : PathMean P) (x : PathFactor X) (y : PathFactor Y) (u : PathFactor U)
    (i : Fast X) (j : Fast Y) (k : Fast U)
    (a : 384 ≤ r) : 0 < (profile P X Y U m.model.X n.model.X r).d := by
  have d : 0<r := by grind
  have e := le_of_lt d
  have v := m.rhoPositive e
  have w := n.rhoPositive e
  have g : 0 < (m.model.X r).v := v
  have h : 0 < (n.model.X r).v := w
  have t := rateGain m e
  have z := rateGain n e
  have b := mul_le_mul_of_nonneg_right (i _ a) (le_of_lt g)
  have c := mul_le_mul_of_nonneg_right (j _ a) (le_of_lt h)
  have f := mul_le_mul_of_nonneg_right (k _ a)
    (mul_nonneg e (mul_nonneg (le_of_lt g) (le_of_lt h)))
  have := mul_nonneg (x.signs r e).1 t
  have := mul_nonneg (y.signs r e).1 z
  have := mul_nonneg (mul_nonneg (u.signs r e).1 t) (mul_nonneg e (le_of_lt h))
  have := mul_nonneg (mul_nonneg (u.signs r e).1 z) (mul_nonneg e (le_of_lt g))
  have pp := lt_of_le_of_lt (p.pos 0 (le_refl _)).1
    (p.twice.strict hc (le_refl _) d (fun _ l _ => (p.pos _ (le_of_lt l)).2))
  have := mul_pos d pp
  apply (mul_lt_mul_iff_of_pos_left d).mp
  simp only [profile,YLow.mean,interval,junction,rate,YLow.add,times]
  grind
#print axioms anchor
end Correct
