import Realize
import BernBasic
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace RealRestart
open Polynomial

/-- Transfer the elementary polynomial syntax to ordinary real polynomials. -/
theorem asPolynomial {f : ℝ → ℝ} (h : Bern.Polynomial f) :
    ∃ p : Polynomial ℝ, f = fun x => p.eval x := by
  induction h with
  | const c => exact ⟨C c,funext fun _ => eval_C.symm⟩
  | ident => exact ⟨X,funext fun _ => eval_X.symm⟩
  | add _ _ a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨p+q,funext fun _ => eval_add.symm⟩
  | mul _ _ a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨p*q,funext fun _ => eval_mul.symm⟩

#print axioms asPolynomial
end RealRestart
