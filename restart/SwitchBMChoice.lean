import SwitchBMBalance
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}

variable {d ε u₀ v₀ : R}
open Switch.Design
variable {j i : Row R} {L T H δ : R} {js ks : List (Row R)} {X Y : Nat → R}
variable {cs : List R}
variable {B : Board R} {I : Type}
namespace Board
variable {P : (Nat → R) → R}
variable {V : (Nat → R) → R → R → R}


def Tied (B : Board R) (V : (Nat → R) → R → R → R) (X : Nat → R) :=
  ∀ i∈B.js, B.delta V i X=0

theorem Game.solve (hc : CompleteUnit R) (g : Game B V) :
    ∃ X,Cube X ∧ B.Tied V X := by
  classical
  let I := fun n i => i∈B.js ∧ i.key=n
  let f := fun n => if h : ∃ i,I n i then B.delta V (Classical.choose h) else fun _ => 0
  have d (i : Row R) (m : i∈B.js) : f i.key=B.delta V i := by
    have h : ∃ j,I i.key j := ⟨i,m,rfl⟩
    unfold f; rw [dif_pos h]
    have z := Classical.choose_spec h
    have u : Classical.choose h=i := by
      rcases orderedPair B.plan.ordered m z.1 with v|v|v
      · exact v
      · have := v.1; have := z.2; omega
      have := v.1; have := z.2; omega
    rw [u]
  obtain ⟨X,p,y⟩ := matchAll hc (B.js.map Row.key) f (by
    intro k m
    obtain ⟨j,n,rfl⟩ := List.mem_map.mp m
    rw [d j n]; exact ⟨_,g.balanced n⟩)
  exact ⟨X,p,fun i m => by rw [←d i m]; exact y _ (List.mem_map.mpr ⟨i,m,rfl⟩)⟩

def On (B : Board R) (js : List (Row R)) (x : R) :=
  B.L≤x ∧ x≤B.T ∨ ∃ i∈js,i.lo≤x ∧ x≤i.hi

structure Segment (B : Board R) (js : List (Row R)) : Prop where
  sub : ∀ i∈js,i∈B.js
  ord : js.Pairwise (fun j i => Earlier i j)
  incl : ∀ i∈js,∀ j∈B.js,Earlier j i → j∈js

theorem Segment.tail (t : B.Segment (i::js)) : B.Segment js := by
  have p := List.pairwise_cons.mp t.ord
  refine ⟨fun _ h => t.sub _ (by simp [h]),p.2,?_⟩
  intro j m k h g
  rcases List.mem_cons.mp (t.incl _ (by simp [m]) _ h g) with l|l
  · have := (p.1 j m).1; have := g.1; grind
  exact l

theorem Segment.before (t : B.Segment (i::js)) (h : B.On js x) : B.L≤x ∧ x≤i.lo := by
  rcases h with h|⟨j,m,l,u⟩
  · exact ⟨h.1,le_trans h.2 (B.plan.low _ (t.sub _ (by simp)))⟩
  have a := (List.pairwise_cons.mp t.ord).1 j m
  exact ⟨le_trans (le_of_lt B.home.lt) (le_trans (B.plan.low _ (t.tail.sub _ m)) l),
    le_trans u a.2.2.1⟩

theorem Segment.full (t : B.Segment (i::js)) (h : B.L≤x) (u : x<i.lo) : B.On js x := by
  have m := t.sub i (by simp)
  rcases B.homeOrRow m u with j|⟨j,n,v,d,e⟩
  · exact .inl ⟨h,j⟩
  have p := t.incl i (by simp) j n v
  exact .inr ⟨j,(List.mem_cons.mp p).resolve_left (by have := v.1; grind),d,e⟩

theorem onMore (h : B.On js x) : B.On (i::js) x := by
  rcases h with h|⟨j,m,l,u⟩
  · exact .inl h
  exact .inr ⟨j,by simp [m],l,u⟩

theorem onSplit (h : B.On (i::js) x) : B.On js x ∨ i.lo≤x ∧ x≤i.hi := by
  rcases h with h|⟨j,m,l,u⟩
  · exact .inl (.inl h)
  rcases List.mem_cons.mp m with rfl|m
  · exact .inr ⟨l,u⟩
  exact .inl (.inr ⟨j,m,l,u⟩)

def neg (V : (Nat → R) → R → R → R) (X : Nat → R) (c x : R) := -V X c x

theorem Game.extendOne (g : Game B V) (p : Cube X) (h : B.Tied V X)
    (t : B.Segment (i::js)) :
    ∃ x y, Extend (neg V X) (B.On js) (B.On (i::js)) i.cost x y := by
  have m := t.sub i (by simp)
  obtain ⟨x,y,l,r,u⟩ := g.heights m p
  have a := (g.left m p l).1
  have b := (g.right m p r).1
  have y0 := (B.plan.sound _ m).low
  have xp := le_trans (le_of_lt B.home.low) l.1
  have j := t.full l.1 a
  have e := h i m
  have v (s : R) (n : B.On (i::js) s) : V X i.cost s≤V X i.cost x := by
    rcases onSplit n with w|w
    · exact l.2.2 s (t.before w).1 (t.before w).2
    have := r.2.2 s w.1 w.2; grind
  refine ⟨x,y,(B.plan.sound _ m).positive,fun _ w => onMore w,
    fun _ w => lt_of_le_of_lt (t.before w).2 b,?_,j,
    ⟨onMore j,xp,?_⟩,⟨.inr ⟨i,by simp,r.1,r.2.1⟩,by grind,?_⟩⟩
  · intro s n w; exact lt_of_lt_of_le a ((onSplit n).resolve_left w).1
  all_goals intro s n _; have := v s n; unfold neg; grind

theorem Game.schedule (g : Game B V) (p : Cube X) (h : B.Tied V X) (t : B.Segment js)
    (w : (js.map Row.cost).Pairwise (· ≤ ·)) : Schedule (neg V X) (js.map Row.cost) (B.On js) := by
  induction js with
  | nil => exact .base _
  | cons i js ih =>
    obtain ⟨x,y,u⟩ := g.extendOne p h t
    rw [List.map_cons] at w ⊢
    have a := List.pairwise_cons.mp w
    exact .add (ih t.tail a.2) a.1 u

#print axioms Game.schedule
end Board
end Switch.BM
