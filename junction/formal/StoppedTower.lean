import Std
open Std
namespace Stopped
namespace Tower
variable {α : Type}
abbrev Box (α : Type) := α → Prop
def Sub (x y : Box α) := ∀ a,x a → y a
def union (t : Box (Box α)) : Box α := fun a => ∃ x,t x ∧ x a
def Chain (t : Box (Box α)) := ∀ x,t x → ∀ y,t y → Sub x y ∨ Sub y x

variable {x y z : Box α} {t : Box (Box α)}
theorem Sub.refl (x : Box α) : Sub x x := fun _ h => h
theorem Sub.trans (p : Sub x y) (q : Sub y z) : Sub x z := fun a h => q a (p a h)
theorem Sub.equal (p : Sub x y) (q : Sub y x) : x=y :=
  funext fun a => propext ⟨p a,q a⟩
theorem below (u : t x) : Sub x (union t) := fun _ h => ⟨_,u,h⟩
theorem above (u : ∀ y,t y → Sub y x) : Sub (union t) x := by
  rintro a ⟨y,h,k⟩;exact u y h a k

inductive Reach (a : Box α) (f : Box α → Box α) : Box α → Prop
  | start : Reach a f a
  | step {x} : Reach a f x → Reach a f (f x)
  | merge {t} : (∃ x,t x) → Chain t → (∀ x,t x → Reach a f x) → Reach a f (union t)

variable {a : Box α} {f : Box α → Box α}

theorem base (p : Reach a f x) (s : ∀ v, Sub v (f v)) : Sub a x := by
  induction p with
  | start => exact .refl _
  | step _ ih => exact ih.trans (s _)
  | merge ne _ _ ih =>
    obtain ⟨v,k⟩:=ne
    exact (ih v k).trans (below k)

def Gap (a : Box α) (f : Box α → Box α) (x : Box α) :=
  ∀ y, Reach a f y → ¬ Sub x y → Sub (f y) x

theorem compare (p : Reach a f x) (g : Gap a f x) (u : Reach a f y)
    (s : ∀ v, Sub v (f v)) : Sub y x ∨ Sub (f x) y := by
  classical
  induction u with
  | start => exact Or.inl (base p s)
  | @step v pv ih =>
    rcases ih with h|h
    · by_cases k : Sub x v
      · rw [h.equal k];exact Or.inr (.refl _)
      exact Or.inl (g _ pv k)
    exact Or.inr (h.trans (s _))
  | @merge t _ _ _ ih =>
    by_cases q : ∃ y,t y ∧ Sub (f x) y
    · obtain ⟨_,b,d⟩:=q;exact Or.inr (d.trans (below b))
    exact Or.inl (above (fun y u => (ih y u).resolve_right (fun h => q ⟨_,u,h⟩)))

theorem gap (p : Reach a f x) (s : ∀ v, Sub v (f v)) : Gap a f x := by
  classical
  induction p with
  | start => exact fun _ b k => False.elim (k (base b s))
  | @step v h ih =>
    intro y p j
    have l:=(compare h ih p s).resolve_right j
    by_cases e : Sub v y
    · rw [l.equal e];exact .refl _
    exact (ih y p e).trans (s _)
  | @merge t _ _ _ ih =>
    intro y p k
    by_cases h : ∃ z,t z ∧ ¬ Sub z y
    · obtain ⟨z,l,u⟩:=h
      exact (ih z l y p u).trans (below l)
    exact False.elim (k (above (fun z l => Classical.byContradiction (fun u => h ⟨_,l,u⟩))))

theorem fixed (a : Box α) (f : Box α → Box α) (s : ∀ v,Sub v (f v)) :
    ∃ x, Reach a f x ∧ f x=x := by
  have u : Reach a f (union (Reach a f)) := by
    refine .merge ⟨a,.start⟩ ?_ (fun _ p => p)
    intro x p y q
    rcases compare p (gap p s) q s with h | h
    · exact Or.inr h
    exact Or.inl ((s _).trans h)
  exact ⟨_,u,Sub.equal (below (Reach.step u)) (s _)⟩

theorem maximal {D : Box (Box α)} (h : D a)
    (chain : ∀ t, (∃ x,t x) → Chain t → (∀ x,t x → D x) → D (union t)) :
    ∃ x, D x ∧ Sub a x ∧ ∀ y,D y → Sub x y → Sub y x := by
  classical
  let better (x y : Box α) := D y ∧ Sub x y ∧ ¬ Sub y x
  let f (x : Box α) := if e : ∃ y,better x y then Classical.choose e else x
  have s (x : Box α) : Sub x (f x) := by
    unfold f;split
    · next e => exact (Classical.choose_spec e).2.1
    exact .refl _
  obtain ⟨x,p,k⟩:=fixed a f s
  have valid {v} (q : Reach a f v) : D v := by
    induction q with
    | start => exact h
    | step _ ih =>
      unfold f;split
      · next e => exact (Classical.choose_spec e).1
      exact ih
    | merge n b _ ih => exact chain _ n b ih
  refine ⟨x,valid p,base p s,?_⟩
  intro y q r
  apply Classical.byContradiction
  intro w
  have e : ∃ z,better x z:=⟨y,q,r,w⟩
  unfold f at k
  rw [dif_pos e] at k
  exact (Classical.choose_spec e).2.2 (by rw [k];exact .refl _)
#print axioms maximal
end Tower
end Stopped
