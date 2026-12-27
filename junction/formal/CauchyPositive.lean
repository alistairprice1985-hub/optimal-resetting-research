import CauchyCancel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Cauchy
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {F A B : Type} [Field F]

/-- Expansion at one extra constant row. -/
theorem extra (rs : List (Option F)) (xs : List F) :
    minor (none::rs) xs = pick xs (fun _ ys => minor rs ys) := by
  unfold minor
  rw [expand_row]
  apply pick_congr
  intro y ys _
  simp only [entry]; grind

theorem extra_one {rs : List (Option F)} {xs : List F}
    (h : minor (none::rs) xs ≠ 0) :
    pick xs (fun _ ys => (minor (none::rs) xs)⁻¹ * minor rs ys) = 1 := by
  rw [pick_scale,←extra,Field.inv_mul_cancel h]

theorem rest {x : A} {xs ys : List A} (p : xs.Perm (x::ys)) (a : A) (h : a ∈ ys) :
    a ∈ xs := p.mem_iff.mpr (List.mem_cons_of_mem _ h)

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem pick_nn (xs : List A) (f : A → List A → F)
    (h : ∀ a ys, xs.Perm (a::ys) → 0 ≤ f a ys) :
    0 ≤ pick xs f := by
  induction xs generalizing f with
  | nil => exact le_refl _
  | cons x xs ih =>
    have e := ih (fun a ys => f a (x::ys)) (fun a ys p => h a _ ((p.cons x).trans (.swap _ _ _)))
    have := h x xs (.refl _)
    rw [pick]; grind

theorem pick_pos (xs : List A) (f : A → List A → F)
    (ne : xs ≠ []) (h : ∀ a ys, xs.Perm (a::ys) → 0 < f a ys) :
    0 < pick xs f := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have e := pick_nn xs (fun a ys => f a (x::ys))
      (fun a ys p => le_of_lt (h a _ ((p.cons x).trans (.swap _ _ _))))
    have := h x xs (.refl _)
    rw [pick]; grind

theorem per_pos (g : A → B → F) (rs : List A) (xs : List B) (len : rs.length = xs.length)
    (h : ∀ a ∈ rs, ∀ x ∈ xs, 0 < g a x) : 0 < per g rs xs := by
  induction xs generalizing rs with
  | nil =>
    have : rs = [] := List.length_eq_zero_iff.mp len
    subst rs; simp only [per,if_true]; grind
  | cons x xs ih =>
    rw [per]
    apply pick_pos
    · intro e; subst rs; simp at len
    intro a as p
    have l := p.length_eq
    simp only [List.length_cons] at len l
    exact mul_pos (h a (restrict p) x (by simp))
      (ih as (by omega) fun b hb y hy => h b (rest p b hb) y (List.mem_cons_of_mem x hy))

def goodRows (rs : List (Option F)) := ∀ b, some b ∈ rs → 0 ≤ b

def goodCols (xs : List F) := ∀ x ∈ xs, 0 < x

theorem valid_of_pos {rs : List (Option F)} {x : F} (h : goodRows rs) (u : 0 < x) :
    valid rs x := by
  intro b hb
  have := h b hb
  grind

theorem minor_pos {rs : List (Option F)} {xs : List F} (h : goodRows rs)
    (u : goodCols xs) (len : rs.length = xs.length) : 0 < minor rs xs := by
  apply per_pos entry rs xs len
  intro a ha x hx
  cases a with
  | none => rw [entry]; grind
  | some b =>
    have := h b ha
    have := u x hx
    rw [entry]
    exact inv_pos_iff.mpr (by grind)

theorem norm_pos {rs : List (Option F)} {xs : List F} (h : goodRows rs)
    (u : goodCols xs) (len : rs.length + 1 = xs.length) :
    0 < minor (none::rs) xs := by
  apply minor_pos (rs:=none::rs) _ u len
  intro b hb
  exact h b (by simpa using hb)

theorem real_weights {rs : List (Option F)} {xs : List F} (h : goodRows rs)
    (u : goodCols xs) (len : rs.length + 1 = xs.length) :
    let c := (minor (none::rs) xs)⁻¹
    pick xs (fun _ ys => c * minor rs ys) = 1 ∧
    ∀ x ys, xs.Perm (x::ys) → 0 < c * minor rs ys ∧
      (x ∉ ys → c * minor rs ys * score rs x +
        pick ys (fun y zs => (c * minor rs (x::zs) - c * minor rs ys)/(x-y)) = 0) := by
  have hp := norm_pos h u len
  refine ⟨extra_one (by grind),?_⟩
  intro x ys p
  have l := p.length_eq
  simp only [List.length_cons] at l
  refine ⟨mul_pos (inv_pos_iff.mpr hp) (minor_pos h (fun y hy => u y (rest p y hy)) (by omega)),?_⟩
  intro ne
  exact normalized (valid_of_pos h (u _ (restrict p)))
    (fun y hy => valid_of_pos h (u _ (rest p y hy))) ne _
#print axioms real_weights
end Cauchy
