import CorrectGate
import CorrectLens
import CorrectStripe
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Taylor GreenArm
namespace Tip
variable {u : Nat → Tip R} {α H X Q Z : R} {r z : Nat → R}
open Short.Vol
variable {b c k : R} {P S Y U W : R → Jet R} {A : Nat → R} {t : Tip R}
noncomputable def contestRaw (w : R → Stripe t) (P S Y U : R → Jet R) :=
  fun y => raw P S Y U t.m.model.X (w y).n.model.X
theorem contest (j : Lens b c P S Y U W A k) (w : R → Stripe t)
    {C : R} (cp : 0<C) (l : Gate.Lip (fun y r => (w y).n.model.rho r) C 384) :
    ∃ D, Gate.Contest (contestRaw w P S Y U) D 384 := by
  have hc := t.seg.complete
  have i := j.part
  let v := (Y 384).v+(U 384).v*(384*t.m.model.mass)
  have n : 0≤(384:R) := by grind
  have hn : 0≤v := by
    have := (i.yp.signs 384 n).1
    have := mul_nonneg (j.uf.signs _ n).1 (mul_nonneg n (le_of_lt (mp t.m)))
    unfold v;grind
  have cr (y) := i.pp.toCurve.mean i.xp.toCurve i.yp.toCurve j.uf.toCurve
    t.m.model.smooth (w y).n.model.smooth
  refine ⟨C*(v+1),mul_pos cp (by grind),?_,fun y _ => ⟨_,(cr y).diff⟩,?_⟩
  · intro y z hy hz yz r hr
    have i0 := hr.1
    have m := monotone hc i.yp.diff i0 hr.2 (fun s g _ => (i.yp.signs _ (le_trans i0 (le_of_lt g))).2.1)
    have o := monotone hc j.uf.diff i0 hr.2 (fun s g _ => (j.uf.signs _ (le_trans i0 (le_of_lt g))).2.1)
    have u : t.m.model.rho r≤t.m.model.mass := by
      have a := (regulated t.m).jensen hc i0
      change _ ∧ t.m.model.rho r*t.m.model.mass⁻¹≤1 at a
      have e := Field.mul_inv_cancel (a:=t.m.model.mass) (by have := mp t.m;grind)
      exact YLow.cancel (inv_pos_iff.mpr (mp t.m)) (by grind)
    have q := le_of_lt (t.m.rhoPositive i0)
    have d := (j.uf.signs _ i0).1
    have y0 := (i.yp.signs _ i0).1
    let F := (Y r).v+(U r).v*(r*t.m.model.rho r)
    have hp : 0≤F := by have := mul_nonneg d (mul_nonneg i0 q);unfold F;grind
    have hl : F≤v+1 := by
      have := YLow.product d (mul_nonneg i0 q) o (YLow.product i0 q hr.2 u)
      unfold v F;grind
    have a := l y z hy hz yz r hr
    have := mul_le_mul_of_nonneg_left a.1 hp
    have := mul_le_mul_of_nonneg_left a.2 hp
    have := mul_le_mul_of_nonneg_right hl (mul_nonneg (le_of_lt cp) (show 0≤z-y by grind))
    simp only [contestRaw,raw,val,profile,YLow.mean,YLow.interval,junction,YLow.add,times,rate,Short.Green.Arm.X]
    unfold F at *
    grind
  intro y _ r hr
  have a := fastScale (mul_pos i.bp i.cp) i.gives.curve j.uf.toCurve i.norm
    (fast hc i.gives (by have := j.wm;have := i.one;grind))
  exact monotone hc (cr y).diff n hr (fun x g _ =>
    le_of_lt (anchor hc t.m (w y).n i.pp i.xp i.yp j.uf j.xf j.yf a (le_of_lt g)))
#print axioms contest
end Tip
end Correct
