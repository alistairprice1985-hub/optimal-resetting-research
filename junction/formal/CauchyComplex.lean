import CauchyGrowth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Cauchy
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F R A B : Type} [Field F] [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

namespace Ray
variable (N : Ray F R)

theorem inv_law {x : F} (h : 0 < N.mag x) : N.mag x * N.mag x⁻¹ = 1 := by
  have ne : x ≠ 0 := by intro e; rw [e,N.zero] at h; grind
  rw [←N.mul,Field.mul_inv_cancel ne,N.one]

theorem inv_bound {x y : F} (h : 0 < N.mag y) (u : 0 < N.mag x)
    (l : N.mag x ≤ 5 * N.mag y) : N.mag y⁻¹ ≤ 5 * N.mag x⁻¹ := by
  have i := N.inv_law h
  have j := N.inv_law u
  apply (mul_le_mul_iff_of_pos_left h).mp
  have := mul_le_mul_of_nonneg_right l (N.nn x⁻¹)
  grind

def Anchor (rs : List (Option F)) (w : F) :=
  1 ≤ 4 * N.mag w ∧ ∀ b, some b ∈ rs →
    N.mag b ≤ N.mag (b+w) ∧ N.mag w ≤ N.mag (b+w)

theorem Anchor.validAt {N : Ray F R} {rs : List (Option F)} {w : F}
    (h : N.Anchor rs w) : valid rs w := by
  intro b hb he
  have l := (h.2 b hb).2
  rw [he,N.zero] at l
  have := h.1
  grind

theorem entry_real {rs : List (Option F)} {x : F}
    (h : ∀ b, some b ∈ rs → N.real b)
    (u : N.real x ∧ 0 < N.mag x) :
    ∀ a ∈ rs, N.real (entry a x) ∧ 0 < N.mag (entry a x) := by
  intro a ha
  cases a with
  | none => rw [entry,N.one]; exact ⟨N.ro, by grind⟩
  | some b =>
    have t : 0 < N.mag (b+x) := by
      rw [N.add (h b ha) u.1]
      have := N.nn b
      grind
    have ne : b+x ≠ 0 := by intro e; rw [e,N.zero] at t; grind
    rw [entry]
    refine ⟨N.ri (N.ra (h b ha) u.1) ne,?_⟩
    have i := N.inv_law t
    have := N.nn (b+x)⁻¹
    apply (mul_lt_mul_iff_of_pos_left t).mp
    rw [i]
    grind

theorem entry_bound {rs : List (Option F)} {x w : F}
    (h : ∀ b, some b ∈ rs → N.real b)
    (u : N.real x ∧ 0 < N.mag x ∧ N.mag x ≤ 1)
    (v : N.Anchor rs w) :
    ∀ a ∈ rs, N.mag (entry a w) ≤ 5 * N.mag (entry a x) := by
  intro a ha
  cases a with
  | none => rw [entry,entry,N.one]; grind
  | some b =>
    rw [entry,entry]
    have i := v.1
    have j := v.2 b ha
    have t := N.add (h b ha) u.1
    have := N.nn b
    apply N.inv_bound <;> grind

theorem pick_mag (xs : List A) (f : A → List A → F)
    (h : ∀ a ys, xs.Perm (a::ys) → N.real (f a ys)) :
    N.mag (pick xs f) = pick xs (fun a ys => N.mag (f a ys)) := by
  induction xs generalizing f with
  | nil => exact N.zero
  | cons x xs ih =>
    have t : ∀ a ys, xs.Perm (a::ys) → N.real (f a (x::ys)) :=
      fun a ys p => h a _ ((p.cons x).trans (.swap _ _ _))
    rw [pick,pick,N.add (h x xs (.refl _)) (N.pick_real xs (fun a ys => f a (x::ys)) t),
      ih (fun a ys => f a (x::ys)) t]

theorem per_mag (g : A → B → F) (rs : List A) (xs : List B)
    (h : ∀ a ∈ rs, ∀ x ∈ xs, N.real (g a x)) :
    N.mag (per g rs xs) = per (fun a x => N.mag (g a x)) rs xs := by
  induction xs generalizing rs with
  | nil =>
    rw [per,per]
    split
    · exact N.one
    · exact N.zero
  | cons x xs ih =>
    rw [per,per,N.pick_mag]
    · apply pick_congr
      intro a as p
      rw [N.mul,ih as (fun b hb y hy => h b (rest p b hb) y (List.mem_cons_of_mem x hy))]
    · intro a as p
      exact N.rm (h a (restrict p) x (by simp))
        (N.per_real g as xs fun b hb y hy => h b (rest p b hb) y (List.mem_cons_of_mem x hy))

theorem positive {rs : List (Option F)} {xs : List F} (len : rs.length = xs.length)
    (h : ∀ b, some b ∈ rs → N.real b)
    (u : ∀ x ∈ xs, N.real x ∧ 0 < N.mag x) :
    0 < N.mag (minor rs xs) := by
  unfold minor
  rw [N.per_mag entry rs xs (fun a ha x hx => (N.entry_real h (u x hx) a ha).1)]
  exact per_pos _ rs xs len (fun a ha x hx => (N.entry_real h (u x hx) a ha).2)

theorem gamma {rs : List (Option F)} {xs : List F} {w : F}
    (len : rs.length+1 = xs.length)
    (h : ∀ b, some b ∈ rs → N.real b)
    (u : ∀ x ∈ xs, N.real x ∧ 0 < N.mag x ∧ N.mag x ≤ 1)
    (v : N.Anchor rs w) :
    let c := (minor (none::rs) xs)⁻¹
    c * minor (none::rs) xs = 1 ∧
    pick xs (fun _ ys => c * minor rs ys) = 1 ∧
    ∀ x ys, xs.Perm (x::ys) →
      N.mag (c * minor (none::rs) (w::ys)) ≤ 5 * (xs.length:R) * N.mag (c * minor rs ys) := by
  have t : 0 < N.mag (minor (none::rs) xs) :=
    N.positive (rs:=none::rs) len (fun b hb => h b (by simpa using hb))
      (fun x hx => ⟨(u x hx).1,(u x hx).2.1⟩)
  have ne : minor (none::rs) xs ≠ 0 := by intro e; rw [e,N.zero] at t; grind
  refine ⟨Field.inv_mul_cancel ne,extra_one ne,?_⟩
  intro x ys p
  rw [p.length_eq,List.length_cons]
  apply N.growth
  · intro a ha y hy
    have i := u y (rest p y hy)
    exact (N.entry_real h ⟨i.1,i.2.1⟩ a ha).1
  · exact fun a ha y hy => N.entry_bound h (u y (rest p y hy)) v a ha

#print axioms gamma
end Ray
end Cauchy
