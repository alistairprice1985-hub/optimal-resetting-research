import CorrectGain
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
namespace Run
variable (j : Run u α H X Q) {b c k : R} {P S : R → Jet R}
include j
theorem vanish : Lim (fun i => (u i).m.model.mass⁻¹) 0 := by
  have l := j.converges.2.1
  apply l.ratio (j.el.pow 4) (by have := j.xp;grind)
  · apply Late.all
    intro i
    rw [mass,Semiring.mul_assoc,Field.mul_inv_cancel (by have := mp (u i).m;grind)]
    grind
  grind

theorem scaledLoad (b c k : R) :
    ∃ v : Nat → R, Lim v (Raw.unit b c*(3*X)⁻¹*k) ∧
      ∀ i, Raw.coeff b c k (u i).m=(u i).e^4*v i := by
  have l := j.converges.2.1.inv (by have := j.xp;grind)
  refine ⟨_,((Lim.const (Raw.unit b c)).mul l).mul (Lim.const k),?_⟩
  intro i
  have x := mp (u i).m
  have y : 0<(u i).mass := by
    have a := mul_pos (u i).ep (u i).ep
    exact mul_pos (by have := mul_pos a a;grind) x
  have q := Field.mul_inv_cancel (a:=(u i).mass) (by grind)
  have h : (u i).m.model.mass⁻¹=(u i).e^4*(u i).mass⁻¹ := by
    rw [show (u i).mass*(u i).mass⁻¹=(u i).m.model.mass*((u i).e^4*(u i).mass⁻¹) by unfold mass;grind] at q
    have := Field.mul_inv_cancel (a:=(u i).m.model.mass) (by grind)
    exact le_antisymm (YLow.cancel x (by grind)) (YLow.cancel x (by grind))
  unfold Raw.coeff
  rw [h];grind

theorem shift (b c : R) (p : Curve P) (s : Curve S)
    (rp : ∀ i, 0<r i) (rl : Lim r 0) :
    ∃ d : Nat → R, Lim d (Raw.unit b c*((S 0).d-α*(S 0).v)) ∧
      Late (fun i => (Raw.T b c P S (u i).m (r i)).v=r i*d i) := by
  obtain ⟨a,x,k⟩ := Profile.linear p.diff (fun i => le_of_lt (rp i)) rl
  obtain ⟨v,y,h⟩ := Profile.linear s.diff (fun i => le_of_lt (rp i)) rl
  obtain ⟨_,w,_,wl,z,f⟩ := j.response rp rl
  have q := (Lim.const (Raw.unit b c)).mul ((j.vanish.mul x).add
     ((y.mul z).add ((Lim.const (S 0).v).mul wl)))
  refine ⟨_,q.congr (fun _ => rfl) (by grind),?_⟩
  apply (k.and h).imp
  rintro i ⟨g,l⟩
  simp only [Raw.T,Raw.shiftP,Raw.load,scale,fixed,YLow.add,times,g,l]
  change _+Raw.unit b c*((S 0).v+r i*v i)*(u i).phi (r i)=_
  rw [(f i).1];grind
#print axioms shift
#print axioms scaledLoad
end Run
end Tip
end Correct
