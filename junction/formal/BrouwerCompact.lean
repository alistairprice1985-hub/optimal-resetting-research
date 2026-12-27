import BrouwerBasic
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}


def Box (n : Nat) (X : Nat → R) :=
  Supported n X ∧ ∀ i, i<n → 0≤X i ∧ X i≤1

/-- Project successively onto single coordinates. P can describe a cloud
of approximate solutions, with no continuity or closedness assumption. -/
theorem cluster (hc : CompleteUnit R) (P : R → (Nat → R) → Prop)
    (box : ∀ e X, P e X → Box n X)
    (mono : ∀ d e X, 0<d → d≤e → P d X → P e X) (all : ∀ e, 0<e → ∃ X, P e X) :
    ∃ X, Box n X ∧ ∀ e, 0<e → ∃ Y, P e Y ∧ Near n e X Y := by
  suffices w : ∀ k, k≤n → ∃ X, Box k X ∧ ∀ e, 0<e → ∃ Y, P e Y ∧ Near k e X Y from
    w n (by omega)
  intro k b
  induction k with
  | zero =>
    refine ⟨fun _ => 0,⟨fun _ _ => rfl,by intro i h; omega⟩,?_⟩
    intro e l
    obtain ⟨X,x⟩ := all e l
    exact ⟨X,x,by intro i h; omega⟩
  | succ k ih =>
    obtain ⟨X,⟨a,v⟩,u⟩ := ih (by omega)
    let S := fun t : R => 0≤t ∧ ∀ e, 0<e → ∃ Y, P e Y ∧ Near k e X Y ∧ t≤Y k
    have z : S 0 := by
      refine ⟨le_refl _,?_⟩
      intro e p; obtain ⟨Y,y,w⟩ := u e p
      exact ⟨Y,y,w,((box _ _ y).2 k b).1⟩
    have sb : ∀ t, S t → 0≤t ∧ t≤1 := by
      intro t h
      obtain ⟨Y,y,_,l⟩ := h.2 1 zero_lt_one
      exact ⟨h.1,le_trans l ((box _ _ y).2 k b).2⟩
    obtain ⟨s,hi,lo⟩ := hc S z sb
    have lb := hi _ z
    have ub := lo 1 (fun t h => (sb t h).2)
    let Z := fun i => if i=k then s else X i
    refine ⟨Z,⟨?_,?_⟩,?_⟩
    · intro i h; simp only [Z,if_neg (show i≠k by omega),a i (by omega)]
    · intro i h; unfold Z; split
      · exact ⟨lb,ub⟩
      exact v i (by omega)
    intro e p
    have lower : ∃ t, S t ∧ s-e<t := by
      apply Classical.byContradiction; intro bad
      have := lo (s-e) (by
        intro t st
        by_cases l : s-e<t
        · exact False.elim (bad ⟨t,st,l⟩)
        grind)
      grind
    obtain ⟨t,w,l⟩ := lower
    have upper : ∃ d, 0<d ∧ ∀ Y, P d Y → Near k d X Y → Y k<s+e := by
      apply Classical.byContradiction; intro bad
      have := hi (s+e) (by
        refine ⟨by grind,?_⟩; intro d j
        apply Classical.byContradiction; intro fail
        apply bad; refine ⟨d,j,?_⟩; intro Y y q
        by_cases r : s+e≤Y k
        · exact False.elim (fail ⟨Y,y,q,r⟩)
        grind)
      grind
    obtain ⟨d,j,o⟩ := upper
    obtain ⟨r,rp,rd,re⟩ := smaller j p
    obtain ⟨Y,y,q,m⟩ := w.2 r rp
    have := o Y (mono _ _ _ rp (le_of_lt rd) y) (q.mono (le_of_lt rd))
    refine ⟨Y,mono _ _ _ rp (le_of_lt re) y,?_⟩
    intro i h
    by_cases g : i=k
    · subst i; simp only [Z,if_pos]; grind
    simp only [Z,if_neg g]
    exact q.mono (le_of_lt re) i (by omega)

#print axioms cluster
end Brouwer
