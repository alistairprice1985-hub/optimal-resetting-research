import CauchyPositive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Cauchy
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F R A B : Type} [Field F] [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Properties of modulus with its nonnegative real ray used below. -/
structure Ray (F R : Type) [Field F] [Field R] [LE R] where
  mag : F → R
  real : F → Prop
  nn : ∀ x, 0 ≤ mag x
  zero : mag 0 = 0
  one : mag 1 = 1
  mul : ∀ x y, mag (x*y) = mag x * mag y
  tri : ∀ x y, mag (x+y) ≤ mag x + mag y
  rz : real 0
  ro : real 1
  rm : ∀ {x y}, real x → real y → real (x*y)
  ra : ∀ {x y}, real x → real y → real (x+y)
  add : ∀ {x y}, real x → real y → mag (x+y) = mag x + mag y
  ri : ∀ {x}, real x → x ≠ 0 → real x⁻¹

namespace Ray
variable (N : Ray F R)

theorem pick_real (xs : List A) (f : A → List A → F)
    (h : ∀ a ys, xs.Perm (a::ys) → N.real (f a ys)) :
    N.real (pick xs f) := by
  induction xs generalizing f with
  | nil => exact N.rz
  | cons x xs ih =>
    rw [pick]
    exact N.ra (h x xs (.refl _)) (ih (fun a ys => f a (x::ys))
      (fun a ys p => h a _ ((p.cons x).trans (.swap _ _ _))))

theorem per_real (g : A → B → F) (rs : List A) (xs : List B)
    (h : ∀ a ∈ rs, ∀ x ∈ xs, N.real (g a x)) :
    N.real (per g rs xs) := by
  induction xs generalizing rs with
  | nil =>
    rw [per]
    split
    · exact N.ro
    · exact N.rz
  | cons x xs ih =>
    rw [per]
    apply N.pick_real
    intro a as p
    exact N.rm (h a (restrict p) x (by simp))
      (ih as fun b hb y hy => h b (rest p b hb) y (List.mem_cons_of_mem x hy))

theorem compare (xs : List A) (f g : A → List A → F) (c : R)
    (h : ∀ a ys, xs.Perm (a::ys) →
        N.real (g a ys) ∧ N.mag (f a ys) ≤ c * N.mag (g a ys)) :
    N.mag (pick xs f) ≤ c * N.mag (pick xs g) := by
  induction xs generalizing f g with
  | nil => simp only [pick,N.zero]; grind
  | cons x xs ih =>
    have u := h x xs (.refl _)
    have v := ih (fun a ys => f a (x::ys)) (fun a ys => g a (x::ys))
      (fun a ys p => h a _ ((p.cons x).trans (.swap _ _ _)))
    have t := N.pick_real xs (fun a ys => g a (x::ys))
      (fun a ys p => (h a _ ((p.cons x).trans (.swap _ _ _))).1)
    rw [pick,pick,N.add u.1 t]
    apply le_trans (N.tri _ _)
    grind

theorem replace (g : A → B → F) (rs : List A) (xs : List B) (w x : B) (c : R)
    (h : ∀ a ∈ rs, ∀ y ∈ x::xs, N.real (g a y))
    (l : ∀ a ∈ rs, N.mag (g a w) ≤ c * N.mag (g a x)) :
    N.mag (per g rs (w::xs)) ≤ c * N.mag (per g rs (x::xs)) := by
  rw [per,per]
  apply N.compare
  intro a as p
  have t := N.per_real g as xs (fun b hb y hy => h b (rest p b hb) y (List.mem_cons_of_mem x hy))
  refine ⟨N.rm (h a (restrict p) x (by simp)) t,?_⟩
  rw [N.mul,N.mul]
  have := mul_le_mul_of_nonneg_right (l a (restrict p)) (N.nn (per g as xs))
  grind

theorem sum_bound (xs : List A) (f : A → List A → F) (M : R)
    (h : ∀ a ys, xs.Perm (a::ys) → N.mag (f a ys) ≤ M) :
    N.mag (pick xs f) ≤ (xs.length:R) * M := by
  induction xs generalizing f with
  | nil => simp only [pick,N.zero,List.length_nil,Semiring.natCast_zero]; grind
  | cons x xs ih =>
    have u := h x xs (.refl _)
    have v := ih (fun a ys => f a (x::ys)) (fun a ys p => h a _ ((p.cons x).trans (.swap _ _ _)))
    rw [pick,List.length_cons,Semiring.natCast_succ]
    apply le_trans (N.tri _ _)
    grind

theorem growth {rs : List (Option F)} {xs : List F} {w : F}
    (h : ∀ a ∈ rs, ∀ y ∈ xs, N.real (entry a y))
    (l : ∀ a ∈ rs, ∀ x ∈ xs, N.mag (entry a w) ≤ 5 * N.mag (entry a x)) (c : F) :
    N.mag (c * minor (none::rs) (w::xs)) ≤
      5 * (((xs.length+1 : Nat):R)) * N.mag (c * minor rs xs) := by
  rw [N.mul,N.mul,extra]
  have aux : N.mag (pick (w::xs) (fun _ ys => minor rs ys)) ≤
      ((xs.length+1 : Nat):R) * (5 * N.mag (minor rs xs)) := by
    rw [pick,Semiring.natCast_succ]
    apply le_trans (N.tri _ _)
    have u := N.sum_bound xs (fun _ ys => minor rs (w::ys)) (5 * N.mag (minor rs xs)) (by
      intro x ys p
      unfold minor
      rw [cols_perm entry rs p]
      exact N.replace entry rs ys w x 5 (fun a ha y hy => h a ha y (p.mem_iff.mpr hy))
        (fun a ha => l a ha x (restrict p)))
    have := N.nn (minor rs xs)
    grind
  have := mul_le_mul_of_nonneg_left aux (N.nn c)
  grind

end Ray
end Cauchy
