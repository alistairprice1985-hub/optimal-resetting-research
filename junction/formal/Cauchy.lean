import Std
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Cauchy
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F A B : Type} [Field F]

/-- A sum over positions, exposing the selected entry and remaining list.
Equal values in distinct positions contribute separately. -/
def pick : List A → (A → List A → F) → F
 | [], _ => 0
 | a::as, f => f a as + pick as (fun b bs => f b (a::bs))

theorem pick_congr (as : List A) (f g : A → List A → F)
    (h : ∀ a bs, as.Perm (a::bs) → f a bs = g a bs) :
    pick as f = pick as g := by
  induction as generalizing f g with
  | nil => rfl
  | cons a as ih =>
    rw [pick,pick,h a as (.refl _)]
    apply congrArg (_ + ·)
    apply ih
    intro b bs p
    exact h b _ ((p.cons _).trans (.swap _ _ _))

theorem pick_perm {as bs : List A} (p : as.Perm bs) (f : A → List A → F)
    (h : ∀ a xs ys, xs.Perm ys → f a xs = f a ys) :
    pick as f = pick bs f := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih =>
    rw [pick,pick,h a _ _ p]
    exact congrArg (_ + ·) (ih _ (fun b xs ys t => h b _ _ (t.cons a)))
  | swap a b xs =>
    simp only [pick]
    have u := pick_congr xs (fun y ys => f y (b::a::ys)) (fun y ys => f y (a::b::ys))
      (fun y ys _ => h y _ _ (.swap _ _ _))
    rw [u]; grind
  | trans _ _ i j => exact (i f h).trans (j f h)

theorem pick_zero (as : List A) : pick as (fun _ _ => (0:F)) = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [pick,ih]; grind

theorem pick_add (as : List A) (f g : A → List A → F) :
    pick as (fun a bs => f a bs + g a bs) = pick as f + pick as g := by
  induction as generalizing f g with
  | nil => simp only [pick]; grind
  | cons a as ih =>
    simp only [pick]
    rw [ih (fun x xs => f x (a::xs)) (fun x xs => g x (a::xs))]
    grind

theorem pick_scale (as : List A) (c : F) (f : A → List A → F) :
    pick as (fun a bs => c * f a bs) = c * pick as f := by
  induction as generalizing f with
  | nil => simp only [pick]; grind
  | cons a as ih =>
    rw [pick,pick,ih (fun x xs => f x (a::xs))]
    grind

theorem pick_comm (as : List A) (bs : List B) (f : A → List A → B → List B → F) :
    pick as (fun a xs => pick bs (f a xs)) =
    pick bs (fun b ys => pick as (fun a xs => f a xs b ys)) := by
  induction as generalizing f with
  | nil => simp only [pick,pick_zero]
  | cons a as ih =>
    simp only [pick]
    rw [ih (fun x xs => f x (a::xs)),pick_add]

theorem pick_swap (as : List A) (f : A → A → List A → F) :
    pick as (fun x xs => pick xs (fun y ys => f x y ys)) =
    pick as (fun x xs => pick xs (fun y ys => f y x ys)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [pick]
    rw [pick_add,pick_add as (fun x xs => f a x xs),
      ih (fun x y ys => f x y (a::ys))]
    grind

/-- Rectangular convention gives zero unless dimensions agree.
Expand at the first column, choosing each row exactly once. -/
def per (g : A → B → F) (rows : List A) : List B → F
 | [] => if rows = [] then 1 else 0
 | x::xs => pick rows (fun a rs => g a x * per g rs xs)

theorem rows_perm (g : A → B → F) {as bs : List A} (p : as.Perm bs) (xs : List B) :
    per g as xs = per g bs xs := by
  induction xs generalizing as bs with
  | nil =>
    rw [per,per]
    have u := p.length_eq
    simp only [← List.length_eq_zero_iff,u]
  | cons x xs ih =>
    rw [per,per]
    apply pick_perm p
    intro a rs ss t
    rw [ih t]

theorem cols_perm (g : A → B → F) (as : List A) {xs ys : List B} (p : xs.Perm ys) :
    per g as xs = per g as ys := by
  induction p generalizing as with
  | nil => rfl
  | cons x p ih =>
    rw [per,per]
    exact pick_congr _ _ _ fun a rs _ => congrArg (g a x * ·) (ih rs)
  | swap x y xs =>
    simp only [per]
    have expand (u v : B) : pick as (fun a rs => g a u *
        pick rs (fun b ss => g b v * per g ss xs)) =
        pick as (fun a rs => pick rs (fun b ss => g a u * (g b v * per g ss xs))) :=
      pick_congr _ _ _ fun a rs _ => (pick_scale rs (g a u) _).symm
    rw [expand,expand x y,pick_swap as (fun a b ss => g a y * (g b x * per g ss xs))]
    apply pick_congr
    intro a rs _
    apply pick_congr
    intro b ss _
    grind
  | trans _ _ i j => exact (i as).trans (j as)

theorem expand_row (g : A → B → F) (a : A) (as : List A) (xs : List B) :
    per g (a::as) xs = pick xs (fun x ys => g a x * per g as ys) := by
  induction xs generalizing as with
  | nil => simp only [per,pick,List.cons_ne_nil,if_false]
  | cons x xs ih =>
    rw [per,pick,pick]
    apply congrArg (g a x * per g as xs + ·)
    calc
      _ = pick as (fun b rs => pick xs (fun y ys => g b x * (g a y * per g rs ys))) := by
        apply pick_congr
        intro b rs _
        rw [ih rs,pick_scale]
      _ = _ := by
        rw [pick_comm as xs (fun b rs y ys => g b x * (g a y * per g rs ys))]
        apply pick_congr
        intro y ys _
        rw [per,← pick_scale]
        apply pick_congr
        intro b rs _
        grind
end Cauchy
