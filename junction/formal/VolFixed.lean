import VolBounded
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L M : R} {W : R → R} {F : (R → R) → R → R}

/-- Pointwise supremum of the subsolutions, extended by zero. -/
theorem fixed (hc : CompleteUnit R) (hl : 0 ≤ L) (w : Box L M W)
    (p : ∀ f, Box L M f → Nonneg L (F f))
    (m : ∀ f g, Box L M f → Box L M g → Below L f g → Below L (F f) (F g))
    (h : Below L (F W) W) :
    ∃ U, Box L M U ∧ (∀ x, ¬Inside L x → U x=0) ∧ ∀ x, Inside L x → U x=F U x := by
  classical
  have z := w 0 ⟨le_refl _,hl⟩
  have b := le_trans z.1 z.2
  let S := fun f => Box L M f ∧ Below L f W ∧ Below L f (F f)
  have start : S (fun _ => 0) := by
    have k : Box L M (fun _ => 0) := fun _ _ => ⟨le_refl _,b⟩
    exact ⟨k,fun _ a => (w _ a).1,p _ k⟩
  let T := fun x t => ∃ f, S f ∧ t=f x
  have bot (x : R) : T x 0 := ⟨_,start,rfl⟩
  have lub (x : R) (hx : Inside L x) := High.boundedLub hc (T x) (bot x)
    (show 0 < M+1 by grind) (by
      rintro _ ⟨f,q,rfl⟩
      exact ⟨(q.1 x hx).1, le_trans (q.1 x hx).2 (by grind)⟩)
  let U := fun x => if hx : Inside L x then Classical.choose (lub x hx) else 0
  have high (f) (q : S f) : Below L f U := by
    intro x hx
    unfold U
    rw [dif_pos hx]
    exact (Classical.choose_spec (lub x hx)).1 _ ⟨f,q,rfl⟩
  have low (f) (q : ∀ g, S g → Below L g f) : Below L U f := by
    intro x hx
    unfold U
    rw [dif_pos hx]
    apply (Classical.choose_spec (lub x hx)).2
    rintro _ ⟨g,y,rfl⟩
    exact q g y x hx
  have up := low W (fun _ q => q.2.1)
  have boundedU : Box L M U :=
    fun _ a => ⟨high _ start _ a,le_trans (up _ a) (w _ a).2⟩
  have post := low (F U) (fun f q x a =>
    le_trans (q.2.2 x a) (m f U q.1 boundedU (high f q) x a))
  have top : Below L (F U) W :=
    fun _ a => le_trans (m U W boundedU w up _ a) (h _ a)
  have fu : Box L M (F U) :=
    fun _ a => ⟨p U boundedU _ a,le_trans (top _ a) (w _ a).2⟩
  have pr := high (F U) ⟨fu,top,m U _ boundedU fu post⟩
  exact ⟨U,boundedU,fun x a => dif_neg a,fun x a => le_antisymm (post x a) (pr x a)⟩

#print axioms fixed
end Short.Vol
