import CorrectCalc
import CorrectGreen
import TaylorOffset
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor
namespace Profile
variable {r g : Nat → R} {f u : R → R} {a : Nat → R} {W : R → Jet R}
theorem linear (d : Short.D f u) (p : ∀ i, 0≤r i) (l : Lim r 0) :
    ∃ v : Nat → R, Lim v (u 0) ∧ Late (fun i => f (r i)=f 0+r i*v i) := by
  obtain ⟨s,k,w,⟨B,h,j⟩,z⟩ := d.jet 0 (le_refl _)
  have c := (l.up k).and (l.up zero_lt_one)
  have e : Lim (fun i => r i*w 0 (r i)) 0 := by
    apply Lim.sandwich (l.mul (Lim.const (-B)) |>.congr (fun _ => rfl) (by grind))
      (l.mul (Lim.const B) |>.congr (fun _ => rfl) (by grind))
    apply c.imp
    intro i m
    obtain ⟨a,b⟩ := j 0 (r i) (le_refl _) zero_le_one (by have := p i;grind) (by grind)
    exact ⟨mul_le_mul_of_nonneg_left a (p i),mul_le_mul_of_nonneg_left b (p i)⟩
  refine ⟨_,((Lim.const (u 0)).add e).congr (fun _ => rfl) (by grind),?_⟩
  apply c.imp
  intro i m
  have t := p i
  have h0 : 0+r i=r i := by grind
  have := z (r i) (by grind) m.1 (by grind)
  rw [h0] at this
  exact this

theorem continuity (d : Short.D f u) (p : ∀ i, 0≤r i) (l : Lim r 0) :
    Lim (fun i => f (r i)) (f 0) := by
  obtain ⟨v,x,h⟩ := linear d p l
  exact ((Lim.const (f 0)).add (l.mul x)).replace (h.imp fun _ t => t.symm) (by grind)

theorem quadratic (hc : CompleteUnit R) (ent : Entire a) (z : Realizes a W)
    (p : ∀ i, 0≤r i) (l : Lim r 0) :
    ∃ v : Nat → R, Lim v (a 2) ∧ ∀ i, (W (r i)).v=a 0+r i*(a 1+r i*v i) := by
  obtain ⟨F,j⟩ := ent.offset.represent hc
  obtain ⟨G,k⟩ := ent.offset.offset.realize hc
  refine ⟨_,(continuity k.curve.diff p l).congr (fun i => rfl) k.at0.1,?_⟩
  intro i
  have h := transferOffset ent z.val j (p i)
  rw [transferOffset ent.offset j k.val (p i)] at h
  exact h
#print axioms quadratic
end Profile
end Correct
