import Cauchy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Cauchy
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F A : Type} [Field F]

/-- A root row indexed by b has entry 1/(b+x), and none is a constant row. -/
def entry : Option F → F → F
 | none, _ => 1
 | some b, x => (b+x)⁻¹

def term : Option F → F → F
 | none, _ => 0
 | some b, x => (b+x)⁻¹

def valid (rs : List (Option F)) (x : F) := ∀ b, some b ∈ rs → b+x ≠ 0

def score (rs : List (Option F)) (x : F) := pick rs (fun b _ => term b x)

def minor (rs : List (Option F)) (xs : List F) := per entry rs xs

/-- Regular expression for the divided difference, including coincident nodes. -/
def diff (rs : List (Option F)) (x y : F) (ys : List F) :=
  pick rs (fun b ts => term b x * (entry b y * minor ts ys))

theorem restrict {x : A} {xs ys : List A} (p : xs.Perm (x::ys)) : x ∈ xs :=
  p.mem_iff.mpr (by simp)

theorem pick_sub (as : List A) (f g : A → List A → F) :
    pick as (fun a bs => f a bs - g a bs) = pick as f - pick as g := by
  induction as generalizing f g with
  | nil => simp only [pick]; grind
  | cons a as ih =>
    simp only [pick]
    rw [ih (fun x xs => f x (a::xs)) (fun x xs => g x (a::xs))]
    grind

theorem diff_mul {rs : List (Option F)} {x y : F} (vx : valid rs x)
    (vy : valid rs y) (ys : List F) :
    (x-y) * diff rs x y ys = minor rs (y::ys) - minor rs (x::ys) := by
  unfold diff minor
  rw [←pick_scale,per,per,←pick_sub]
  apply pick_congr
  intro b ts p
  cases b with
  | none => simp only [term,entry]; grind
  | some b =>
    have i := Field.mul_inv_cancel (vx b (restrict p))
    have j := Field.mul_inv_cancel (vy b (restrict p))
    simp only [term,entry]
    have aux : (x-y)*(b+x)⁻¹*(b+y)⁻¹ = (b+y)⁻¹-(b+x)⁻¹ := by
      have := congrArg (· * (b+y)⁻¹) i
      have := congrArg (· * (b+x)⁻¹) j
      grind
    have := congrArg (· * per entry ts ys) aux
    grind

theorem diff_div {rs : List (Option F)} {x y : F} (vx : valid rs x)
    (vy : valid rs y) (ne : x ≠ y) (ys : List F) :
    (minor rs (y::ys) - minor rs (x::ys))/(x-y) = diff rs x y ys := by
  rw [Field.div_eq_mul_inv,←diff_mul vx vy ys]
  have i := Field.mul_inv_cancel (show x-y ≠ 0 by grind)
  have := congrArg (· * diff rs x y ys) i
  grind

theorem confluent (rs : List (Option F)) (x : F) (xs : List F) :
    pick xs (fun y ys => diff rs x y ys) = minor rs xs * score rs x := by
  unfold diff score
  rw [pick_comm xs rs (fun y ys b ts => term b x * (entry b y * minor ts ys)),←pick_scale]
  apply pick_congr
  intro b ts p
  rw [pick_scale]
  unfold minor
  rw [rows_perm entry p xs,expand_row]
  grind

/-- Distinguished omitted column x; the remaining columns may repeat. -/
theorem cancellation {rs : List (Option F)} {x : F} {xs : List F}
    (vx : valid rs x) (vs : ∀ y ∈ xs, valid rs y) (ne : x ∉ xs) :
    pick xs (fun y ys => (minor rs xs - minor rs (x::ys))/(x-y))
      = minor rs xs * score rs x := by
  rw [←confluent]
  apply pick_congr
  intro y ys p
  have h : x ≠ y := by intro e; subst y; exact ne (restrict p)
  have e : minor rs xs = minor rs (y::ys) := cols_perm entry rs p
  rw [e,diff_div vx (vs y (restrict p)) h]

theorem normalized {rs : List (Option F)} {x : F} {xs : List F}
    (vx : valid rs x) (vs : ∀ y ∈ xs, valid rs y) (ne : x ∉ xs) (c : F) :
    c * minor rs xs * score rs x +
      pick xs (fun y ys => (c * minor rs (x::ys) - c * minor rs xs)/(x-y)) = 0 := by
  have t := cancellation vx vs ne
  have e := pick_scale xs (-c) (fun y ys => (minor rs xs - minor rs (x::ys))/(x-y))
  rw [t] at e
  have u : pick xs (fun y ys => (c * minor rs (x::ys) - c * minor rs xs)/(x-y)) =
      -c * (minor rs xs * score rs x) := by
    rw [←e]
    apply pick_congr
    intro y ys _
    simp only [Field.div_eq_mul_inv]
    grind
  rw [u]; grind

#print axioms rows_perm
#print axioms cols_perm
#print axioms confluent
#print axioms cancellation
#print axioms normalized
end Cauchy
