import GapRoots
import Mathlib.Tactic.LinearCombination

/-!
The scaled Laguerre polynomials of parameters zero and one via the Rodrigues
recursion. The normalization is n! times the classical polynomial in both cases.
-/

noncomputable section
open Polynomial
namespace BrownianSpan

def lag : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => ((n : ℝ[X]) + 1 - X) * lag n + X * derivative (lag n)

def lagOne (n : ℕ) : ℝ[X] := lag n - derivative (lag n)

theorem lagStep (n : ℕ) : lag (n+1) = ((n : ℝ[X])+1-X) * lag n + X * derivative (lag n) := rfl

theorem lagOneStep (n : ℕ) : lagOne n = lag n - derivative (lag n) := rfl

private theorem deriv_step {n : ℕ}
    (h : X * derivative (derivative (lag n)) +
         (1 - X) * derivative (lag n) + (n : ℝ[X]) * lag n = 0) :
    derivative (lag (n+1)) = ((n : ℝ[X]) + 1) * (derivative (lag n) - lag n) := by
  rw [lag, map_add, derivative_mul, derivative_mul (f := X)]
  simp only [map_sub, map_add, derivative_natCast, derivative_one, derivative_X]
  linear_combination h

theorem lag_ode (n : ℕ) :
    X * derivative (derivative (lag n)) + (1-X) * derivative (lag n) + (n : ℝ[X]) * lag n = 0 := by
  induction n with
  | zero => simp [lag]
  | succ n ih =>
    rw [deriv_step ih, derivative_mul, lagStep n]
    simp only [map_sub, map_add, derivative_natCast, derivative_one, Nat.cast_succ]
    linear_combination ((n : ℝ[X])+1) * ih

theorem lag_deriv (n : ℕ) :
    derivative (lag (n+1)) = -((n : ℝ[X])+1) * lagOne n := by
  rw [deriv_step (lag_ode n), lagOne]
  ring

theorem lagTwo (n : ℕ) :
    lag (n+2) = (2 * (n : ℝ[X])+3-X) * lag (n+1) - (n+1 : ℝ[X])^2 * lag n := by
  rw [lagStep (n+1), lag_deriv, lagStep n, lagOne, Nat.cast_succ]
  ring

theorem lagOneTwo (n : ℕ) :
    lagOne (n+2) = (2 * (n : ℝ[X])+4-X) * lagOne (n+1) -
      ((n : ℝ[X])+1)*(n+2 : ℝ[X]) * lagOne n := by
  rw [lagOneStep (n+2), lag_deriv (n+1), lagStep (n+1), lagOneStep (n+1), lag_deriv n, Nat.cast_succ]
  ring

theorem lagGap {m : ℕ} {ι : Type*} {v b a : ℝ} {r : ι → ℝ} {s : Finset ι}
    (hv : 0 < v) (hb : b < v) (hr : ∀ i ∈ s, r i < b) (ha : a ≠ 0)
    (fac : lag (m+1) = (X-C v) * (C a * (∏ i ∈ s, (X-C (r i)))))
    (critical : eval b (lagOne m) = 0) :
    1 < v - b := by
  refine rootGap hv hb hr ha fac ?_ ?_
  · have e := congrArg (eval v) (lag_ode (m+1))
    have zero : eval v (lag (m+1)) = 0 := by
      rw [fac, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
    simp only [eval_add, eval_mul, eval_X, eval_sub, eval_one, zero, mul_zero, add_zero,
      eval_zero] at e
    linarith
  · rw [lag_deriv, eval_mul, critical, mul_zero]

#print axioms lag_ode
#print axioms lagGap

end BrownianSpan
