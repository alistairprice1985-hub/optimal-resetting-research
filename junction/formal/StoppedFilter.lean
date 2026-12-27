import StoppedTower
import Compact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Tower
variable {P Q : R → Prop}
def thin (P : R → Prop) := ∃ d,0<d ∧ ∀ h,0<h → h≤d → P h
structure Proper (S : (R → Prop) → Prop) : Prop where
  exists_one : ∀ P,S P → ∃ x,P x
  pair : ∀ P Q,S P → S Q → S (fun x => P x ∧ Q x)
  enlarge : ∀ P Q,S P → (∀ x,P x → Q x) → S Q

theorem initial : Proper (thin (R:=R)) := by
  constructor
  · rintro P ⟨a,h,l⟩;exact ⟨a,l _ h (le_refl _)⟩
  · rintro P Q ⟨a,h,l⟩ ⟨b,i,k⟩
    rcases (show a≤b ∨ b≤a from le_total) with m|m
    · exact ⟨a,h,fun x v r => ⟨l x v r,k x v (le_trans r m)⟩⟩
    exact ⟨b,i,fun x v r => ⟨l x v (le_trans r m),k x v r⟩⟩
  rintro P Q ⟨a,h,l⟩ k
  exact ⟨a,h,fun x v r => k _ (l x v r)⟩

theorem mergeProper (t : Box (Box (Box R))) (l : Chain t) (r : ∀ x,t x → Proper x) :
    Proper (union t) := by
  constructor
  · rintro P ⟨x,h,b⟩;exact (r x h).exists_one _ b
  · rintro P Q ⟨x,h,b⟩ ⟨y,u,d⟩
    rcases l x h y u with i|i
    · exact ⟨y,u,(r y u).pair _ _ (i _ b) d⟩
    exact ⟨x,h,(r x h).pair _ _ b (i _ d)⟩
  rintro P Q ⟨x,h,b⟩ k
  exact ⟨x,h,(r x h).enlarge _ _ b k⟩

structure Ultra (R : Type) [Field R] [LE R] [LT R] where
  ev : (R → Prop) → Prop
  ok : Proper ev
  small : ∀ P, thin P → ev P
  decide : ∀ P, ev P ∨ ev (fun x => ¬ P x)

theorem free : Nonempty (Ultra R) := by
  classical
  obtain ⟨T,h,p,r⟩:=maximal (initial (R:=R)) (fun t _ u v => mergeProper t u v)
  refine ⟨⟨T,h,p,?_⟩⟩
  intro P
  by_cases m : T (fun x => ¬ P x)
  · exact Or.inr m
  let U := fun Q : R → Prop => T (fun x => P x → Q x)
  have i : Proper U := by
    constructor
    · intro Q a
      apply Classical.byContradiction
      intro j
      exact m (h.enlarge _ _ a (fun x v z => j ⟨x,v z⟩))
    · intro A B u v
      exact h.enlarge _ _ (h.pair _ _ u v) (fun _ x k => ⟨x.1 k,x.2 k⟩)
    intro A B v a
    exact h.enlarge _ _ v (fun x j k => a x (j k))
  have l : Sub T U := fun _ b => h.enlarge _ _ b (fun _ z _ => z)
  exact Or.inl (r _ i l _ (p _ ⟨1,zero_lt_one,fun _ _ _ x => x⟩))
#print axioms free

end Stopped
