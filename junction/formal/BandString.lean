import BandSolve
import BandModel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
variable {m a b x y d : R} {f g h : T → R}
variable {Y : R} {F : R → T → R}

structure Plan (l : Law T R (fun _ => True)) (F : R → T → R) (Y : R) : Prop where
  space : ∀ y, Space l (F y)
  move : ∀ y z d, Inside Y y → Inside Y z → y-d ≤ z → z ≤ y+d →
     ∀ t, F y t-d ≤ F z t ∧ F z t ≤ F y t+d

namespace Plan
theorem pick (hc : CompleteUnit R) (hm : 0 < m) (p : Plan l F Y) (y r : R) :
    ∃ f : Test l, 0 ≤ r → ∀ t, Inside 1 (f.val t) ∧
      f.val t+r*((p.space y).operator m f).val t=1 := by
  by_cases hr : 0 ≤ r
  · obtain ⟨f,h,k,e⟩ := (p.space y).solve hc (mul_nonneg hr (le_of_lt hm))
    refine ⟨⟨f,h⟩,fun _ t => ⟨k t,?_⟩⟩
    change f t+r*(m*l.I (fun s => low (F y t) (F y s)*f s))=1
    rw [←Semiring.mul_assoc]
    exact e t
  exact ⟨unity _,fun h => False.elim (hr h)⟩

noncomputable def data (hc : CompleteUnit R) (hm : 0 < m) (p : Plan l F Y) :
    StringData R T (Test l) Y m where
  law := l
  X := F
  xpos := fun y _ => (p.space y).unit
  move := p.move
  okK := fun y _ x _ => (p.space y).kernel x
  pos := hm
  A := fun y => (p.space y).form hc hm
  B := inner l m
  one := unity l
  change := fun _ => rfl
  fixed := fun _ => rfl
  val := fun v => v.val
  ok := fun v => v.property
  unit := fun _ => rfl
  inner := fun _ _ => rfl
  kernel := fun _ _ _ _ => rfl
  f := fun y r => Classical.choose (p.pick hc hm y r)
  small := fun y r _ hr t => (Classical.choose_spec (p.pick hc hm y r) hr t).1
  equation := fun y r _ hr t => (Classical.choose_spec (p.pick hc hm y r) hr t).2

#print axioms data
end Plan
end Band
