import CorrectTip
import CorrectTaylor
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
noncomputable def phi (t : Tip R) (r : R) := (normalize t.m.model r).v
theorem expansion (t : Tip R) {s : R} (l : 0<s) :
    ∃ x, t.q-t.m.model.C^3*s≤x ∧ x≤t.q ∧ t.phi s=1+s*(-Raw.moment t.m+s*x) := by
  obtain ⟨x,h⟩ := divide (mul_pos l l) (t.phi s-1+Raw.moment t.m*s)
  have a := compare t.m.model t.seg.complete (mp t.m) (lp t.m) (le_of_lt l)
    (resolves t.m (le_of_lt l))
  change _ ∧ _ ∧ 1-Raw.moment t.m*s+t.q*s^2-t.m.model.C^3*s^3 ≤ t.phi s ∧
    t.phi s ≤ 1-Raw.moment t.m*s+t.q*s^2 at a
  exact ⟨x,YLow.cancel (mul_pos l l) (by grind),YLow.cancel (mul_pos l l) (by grind),by grind⟩

namespace Run
variable (j : Run u α H X Q)
include j
theorem response (rp : ∀ i, 0<r i) (rl : Lim r 0) :
    ∃ v w : Nat → R, Lim v Q ∧ Lim w (-α) ∧
      Lim (fun i => (u i).phi (r i)) 1 ∧
      ∀ i, (u i).phi (r i)=1+r i*w i ∧ w i= -α-(u i).e*(u i).excess α+r i*v i := by
  obtain ⟨_,_,s,l,c⟩ := j.converges
  let v := fun i => Classical.choose ((u i).expansion (rp i))
  let w := fun i => -α-(u i).e*(u i).excess α+r i*v i
  have spec (i : Nat) : (u i).q-(u i).m.model.C^3*r i≤v i ∧ v i≤(u i).q ∧
      (u i).phi (r i)=1+r i*(-Raw.moment (u i).m+r i*v i) :=
    Classical.choose_spec ((u i).expansion (rp i))
  have h : Lim v Q := ((l.sub (c.cube.mul rl)).congr (fun _ => rfl) (by grind)).sandwich l
    (Late.all fun i => ⟨(spec i).1,(spec i).2.1⟩)
  have g : Lim w (-α) := (((Lim.const (-α)).sub (j.el.mul s)).add (rl.mul h)).congr
    (fun _ => rfl) (by grind)
  have y (i : Nat) : (u i).phi (r i)=1+r i*w i := by
    unfold w
    rw [(u i).identity α,(spec i).2.2];grind
  exact ⟨v,w,h,g,((Lim.const 1).add (rl.mul g)).congr (fun i => (y i).symm) (by grind),
    fun i => ⟨y i,rfl⟩⟩

theorem gain {a : Nat → R} {W : R → Jet R} (hc : CompleteUnit R) (ent : Entire a)
    (k : Realizes a W) (o : a 0=1) (s : a 1=α)
    (rp : ∀ i, 0<r i) (rl : Lim r 0) (rz : ∀ i, r i=(u i).e*z i) (zl : Lim z Z) :
    ∃ g : Nat → R, Lim g ((Q-α^2+a 2)*Z^2-H*Z) ∧
      ∀ i, (Raw.G W (u i).m (r i)).v=1+(u i).e^2*g i := by
  obtain ⟨v,w,h,d,p,f⟩ := j.response rp rl
  obtain ⟨l,t,m⟩ := Profile.quadratic hc ent k (fun i => le_of_lt (rp i)) rl
  have c := j.converges.2.2.1
  have y := (((h.add ((Lim.const α).mul d)).add (t.mul p)).mul zl.sq).sub (c.mul zl)
  refine ⟨_,y.congr (fun _ => rfl) (by grind),?_⟩
  intro i
  change (W (r i)).v*(u i).phi (r i)=_
  rw [m i,o,s,(f i).1,(f i).2,rz i];grind
#print axioms gain
end Run
end Tip
end Correct
