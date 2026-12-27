import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A finite gap for a polynomial satisfying the parameter-zero Laguerre differential
equation at its largest root, and the adjacent critical point.
-/

noncomputable section
open Polynomial
namespace BrownianSpan

variable {ι : Type*}

private theorem logPoly (r : ι → ℝ) (s : Finset ι) (x : ℝ)
    (h : ∀ i ∈ s, r i < x) :
    eval x (derivative (∏ i ∈ s, (X - C (r i)))) =
    eval x (∏ i ∈ s, (X - C (r i))) * ∑ i ∈ s, 1 / (x - r i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have h₀ : r i < x := h i (Finset.mem_insert_self _ _)
    have h₁ : ∀ j ∈ s, r j < x := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h₂ : x - r i ≠ 0 := ne_of_gt (sub_pos.mpr h₀)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, derivative_mul, eval_add,
        eval_mul, eval_mul, eval_mul, ih h₁]
    simp only [map_sub, derivative_X, derivative_C, sub_zero, eval_one, eval_sub,
      eval_X, eval_C]
    field_simp

private theorem evalProduct {r : ι → ℝ} {s : Finset ι} {a x : ℝ} (ha : a ≠ 0)
    (h : ∀ i ∈ s, r i < x) :
    eval x (C a * (∏ i ∈ s, (X - C (r i)))) ≠ 0 ∧
    eval x (derivative (C a * (∏ i ∈ s, (X - C (r i))))) =
      eval x (C a * (∏ i ∈ s, (X - C (r i)))) * ∑ i ∈ s, 1 / (x - r i) := by
  constructor
  · rw [eval_mul, eval_C, eval_prod]
    refine mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr ?_)
    intro i hi
    simpa only [eval_sub, eval_X, eval_C] using ne_of_gt (sub_pos.mpr (h i hi))
  · rw [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_mul, logPoly r s x h,
      mul_assoc]

theorem sumGap {v b : ℝ} {r : ι → ℝ} {s : Finset ι}
    (hv : 0 < v) (hb : b < v) (hr : ∀ i ∈ s, r i < b)
    (eqv : 2 * v * (∑ i ∈ s, 1 / (v - r i)) = v - 1)
    (eqb : (v-b) * (∑ i ∈ s, 1 / (b - r i)) = 1) :
    1 < v - b := by
  have hpos : ∀ i ∈ s, 0 ≤ 1 / (v - r i) := by
    intro i hi
    exact (one_div_pos.mpr (sub_pos.mpr ((hr i hi).trans hb))).le
  have lt : (∑ i ∈ s, 1 / (v - r i)) < (1/2 : ℝ) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*v by positivity)
    linarith
  by_contra! hx
  have cmp : (∑ i ∈ s, 1 / (b - r i)) ≤ 2 * (∑ i ∈ s, 1 / (v - r i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    have h₁ : 0 < b - r i := sub_pos.mpr (hr i hi)
    have h₂ : 0 < v - r i := sub_pos.mpr ((hr i hi).trans hb)
    have h₃ := (Finset.single_le_sum hpos hi).trans_lt lt
    have h₄ := (div_lt_iff₀ h₂).mp h₃
    field_simp
    linarith
  have ht := mul_lt_mul_of_pos_left (show (∑ i ∈ s, 1 / (b - r i)) < 1 by linarith)
    (sub_pos.mpr hb)
  linarith

theorem rootGap {P : ℝ[X]} {v b a : ℝ} {r : ι → ℝ} {s : Finset ι}
    (hv : 0 < v) (hb : b < v) (hr : ∀ i ∈ s, r i < b) (ha : a ≠ 0)
    (fac : P = (X - C v) * (C a * (∏ i ∈ s, (X - C (r i)))))
    (ode : v * eval v (derivative (derivative P)) = (v-1) * eval v (derivative P))
    (critical : eval b (derivative P) = 0) :
    1 < v - b := by
  let Q : ℝ[X] := C a * (∏ i ∈ s, (X - C (r i)))
  obtain ⟨pv,dv⟩ := evalProduct ha (show ∀ i ∈ s, r i < v from
    fun i hi => (hr i hi).trans hb)
  obtain ⟨pb,db⟩ := evalProduct ha hr
  have d : derivative P = Q + (X - C v) * derivative Q := by
    rw [fac, derivative_mul]
    simp [Q]
  apply sumGap hv hb hr
  · rw [d, map_add, derivative_mul (f := X - C v)] at ode
    simp only [map_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
      eval_mul (p := X - C v), eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at ode
    change v * (eval v (derivative Q) + eval v (derivative Q)) =
      (v - 1) * eval v Q at ode
    rw [show eval v (derivative Q) = _ from dv] at ode
    apply mul_right_cancel₀ pv
    dsimp [Q] at ode
    linarith
  · rw [d, eval_add, eval_mul (p := X - C v), eval_sub, eval_X, eval_C,
      show eval b (derivative Q) = _ from db] at critical
    apply mul_right_cancel₀ pb
    dsimp [Q] at critical
    linarith

#print axioms rootGap
end BrownianSpan
