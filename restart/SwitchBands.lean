import SwitchFull
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

variable {M : R → R → R} {S T : R → Prop} {cs : List R}

open Classical in
noncomputable def copies (c : R) : List R → Nat
| [] => 0
| e::es => if c=e then copies c es+1 else copies c es

open Classical in
noncomputable def skipAll (c : R) : List R → List R
| [] => []
| e::es => if c=e then skipAll c es else e::skipAll c es

theorem present (c : R) (es : List R) : c∈es ↔ 0<copies c es := by
  induction es with
  | nil => simp [copies]
  | cons e es ih =>
    by_cases h : c=e <;> simp [copies,h,ih]

theorem skipMem (c e : R) (es : List R) : e∈skipAll c es ↔ e≠c ∧ e∈es := by
  induction es with
  | nil => simp [skipAll]
  | cons d es ih =>
    rw [skipAll,List.mem_cons]
    split
    · rw [ih]; grind
    rw [List.mem_cons,ih]; grind

theorem partition (c : R) (es : List R) : (skipAll c es).length + copies c es=es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [skipAll,copies,List.length_cons]
    split <;> try rw [List.length_cons]
    all_goals omega

theorem unchanged (ne : c≠e) (es : List R) : copies e (skipAll c es)=copies e es := by
  induction es with
  | nil => rfl
  | cons d es ih =>
    by_cases h : c=d
    · subst d; simp [skipAll,copies,Ne.symm ne,ih]
    simp only [skipAll,if_neg h,copies,ih]

def Best (M : R → R → R) (S : R → Prop) (c x : R) :=
  S x ∧ 0≤x ∧ ∀ y, S y → 0≤y → M c x ≤ M c y

/-- Append a separated winning point to the old prefix at cost c.
The new prefix T contains S. The previous winner l precedes all new rates.
Rates on the boundary may be assigned to S. -/
structure Extend (M : R → R → R) (S T : R → Prop) (c l r : R) : Prop where
  pos : 0<c
  sub : ∀ x, S x → T x
  later : ∀ x, S x → x<r
  first : ∀ x, T x → ¬S x → l<x
  left : S l
  tied : Best M T c l
  new : Best M T c r

theorem Extend.preserve (h : Extend M S T c a b) (q : Charge M)
    (ce : c≤e) (v : Best M S e x) : Best M T e x := by
  refine ⟨h.sub _ v.1,v.2.1,?_⟩
  intro y ty yp
  by_cases l : S y
  · exact v.2.2 _ l yp
  apply le_trans (v.2.2 _ h.left h.tied.2.1)
  have u := h.tied.2.2 _ ty yp
  by_cases r : c=e
  · rw [←r]; exact u
  exact le_of_lt (q.strict h.pos (by grind) h.tied.2.1 (h.first y ty l) u)

/-- Cheapest specified cost first, last added rate interval first. -/
inductive Schedule (M : R → R → R) : List R → (R → Prop) → Prop
| base (S : R → Prop) : Schedule M [] S
| add {c a b : R} {S T : R → Prop} {cs : List R}
    (old : Schedule M cs S) (low : ∀ e∈cs, c≤e)
    (new : Extend M S T c a b) : Schedule M (c::cs) T

def Demand (M : R → R → R) (cs : List R) (S : R → Prop) :=
  ∀ c∈cs, 0<c ∧ ∃ rs : List R, rs.length=copies c cs+1 ∧ rs.Pairwise (· < ·) ∧
    ∀ x∈rs, Best M S c x

theorem Schedule.demand (q : Charge M) (v : Schedule M cs S) : Demand M cs S := by
  induction v with
  | base => intro c h; simp at h
  | @add c a b S T cs old low h ih =>
    intro d hd
    rw [copies]
    by_cases e : d=c
    · subst d
      rw [if_pos rfl]
      refine ⟨h.pos,?_⟩
      by_cases m : c∈cs
      · obtain ⟨_,rs,l,o,u⟩ := ih _ m
        refine ⟨rs++[b],by simp [l],List.pairwise_append.mpr ⟨o,by simp,?_⟩,?_⟩
        · intro x hx y hy
          rw [List.mem_singleton.mp hy]
          exact h.later x (u x hx).1
        intro x hx
        rcases List.mem_append.mp hx with j|j
        · exact h.preserve q (le_refl _) (u x j)
        rw [List.mem_singleton.mp j]
        exact h.new
      have z : copies c cs=0 := by have := mt (present c cs).mpr m; omega
      refine ⟨[a,b],by simp [z],by simp [h.later a h.left],?_⟩
      intro x hx
      simp at hx
      rcases hx with rfl|rfl
      · exact h.tied
      exact h.new
    have m := (List.mem_cons.mp hd).resolve_left e
    rw [if_neg e]
    obtain ⟨dp,rs,l,o,u⟩ := ih _ m
    exact ⟨dp,rs,l,o,fun _ j => h.preserve q (low _ m) (u _ j)⟩

#print axioms Schedule.demand
end Switch
