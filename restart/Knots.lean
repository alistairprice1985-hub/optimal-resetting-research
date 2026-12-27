import Universal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Universal
namespace Prescription
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {xs ys : List R} {a : R}

/-- Normalize at the point -1 instead of bounding the root locations. -/
def factors : List R → R → R
| [], _ => 1
| a::xs, r => ((r-a)*(1+a)⁻¹)*factors xs r

theorem knotNorm (h : ∀ x ∈ xs, 0 ≤ x) : Norm xs.length 1 (factors xs) := by
  have ho := zero_lt_one (R:=R)
  induction xs with
  | nil =>
    exact ⟨1,by grind,by grind,by intro; rw [factors]⟩
  | cons a xs ih =>
    have ha := h a (by simp)
    have k := ih (fun x hx => h x (by simp [hx]))
    have v : 0 < 1+a := by grind
    have ip := inv_pos_iff.mpr v
    have iv := Field.inv_mul_cancel (show 1+a ≠ 0 by grind)
    have p := mul_nonneg ha (show 0 ≤ (1+a)⁻¹ by grind)
    have y := k.shift.scale (X:=(1+a)⁻¹) (x:=(1+a)⁻¹) (by grind) (by grind)
    have z := k.pad.scale (X:=a*(1+a)⁻¹) (x:=-(a*(1+a)⁻¹)) (by grind) (by grind)
    have e : factors (a::xs) = fun r =>
        (1+a)⁻¹*(r*factors xs r) + -(a*(1+a)⁻¹)*factors xs r := by
      funext r; rw [factors]; grind
    rw [e,List.length_cons]
    exact (y.add z).grow (by grind)

theorem normalized (h : ∀ x ∈ xs, 0 ≤ x) :
    factors xs (-1) = (-1:R)^xs.length := by
  have ho := zero_lt_one (R:=R)
  induction xs with
  | nil => rw [factors,List.length_nil,Semiring.pow_zero]
  | cons a xs ih =>
    have ha := h a (by simp)
    have k := ih (fun x hx => h x (by simp [hx]))
    have iv := Field.inv_mul_cancel (show 1+a ≠ 0 by grind)
    have j : (-1-a)*(1+a)⁻¹ = -1 := by grind
    rw [factors,k,j,List.length_cons,Semiring.pow_succ]
    grind

theorem zeroIff (h : ∀ x ∈ xs, 0 ≤ x) (r : R) :
    factors xs r = 0 ↔ r ∈ xs := by
  have ho := zero_lt_one (R:=R)
  induction xs with
  | nil => rw [factors]; simp; grind
  | cons a xs ih =>
    have ha := h a (by simp)
    have k := ih (fun x hx => h x (by simp [hx]))
    have iv := inv_pos_iff.mpr (show 0 < 1+a by grind)
    rw [factors,List.mem_cons]
    grind

theorem appendVal (xs ys : List R) (r : R) :
    factors (xs++ys) r = factors xs r * factors ys r := by
  induction xs with
  | nil => rw [List.nil_append,factors]; grind
  | cons a xs ih => rw [List.cons_append,factors,factors,ih]; grind

def withZero (includeZero : Bool) (xs : List R) :=
  if includeZero then (0:R) :: (xs++xs) else xs++xs

theorem lengthKnots (z : Bool) (xs : List R) :
    (withZero z xs).length = 2*xs.length+z.toNat := by
  cases z <;> simp [withZero] <;> omega

theorem knotsMem (z : Bool) (xs : List R) (r : R) :
    r ∈ withZero z xs ↔ r ∈ xs ∨ (z = true ∧ r = 0) := by
  cases z <;> simp [withZero] <;> grind

theorem knotsNonneg (z : Bool) (xs : List R) {r : R} (hr : 0 ≤ r) :
    0 ≤ factors (withZero z xs) r := by
  have h : 0 ≤ factors xs r * factors xs r := by
    by_cases s : 0 ≤ factors xs r
    · exact mul_nonneg s s
    have k := mul_nonneg (show 0 ≤ -factors xs r by grind) (show 0 ≤ -factors xs r by grind)
    grind
  cases z with
  | false => change 0 ≤ factors (xs++xs) r; rw [appendVal]; exact h
  | true =>
    change 0 ≤ factors (0::(xs++xs)) r
    rw [factors,appendVal]
    have ho := zero_lt_one (R:=R)
    have j := inv_pos_iff.mpr (show (0:R) < 1+0 by grind)
    exact mul_nonneg (mul_nonneg (by grind) (by grind)) h

#print axioms knotNorm
#print axioms knotsNonneg
end Prescription
