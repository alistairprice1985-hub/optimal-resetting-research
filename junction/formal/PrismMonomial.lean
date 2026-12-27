import PrismCalc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

def tails (u z : C R) : Nat → Nat → C R
  | 0, 0 => real 1
  | 0, _+1 => real 0
  | n+1, 0 => pow z (n+1)
  | n+1, j+1 => u*tails u z n (j+1) + tails u z n j

theorem tailBase (u z : C R) (n : Nat) : tails u z n 0=pow z n := by
  cases n <;> rfl

theorem tailStep (u z : C R) (n j : Nat) :
    tails u z n j=tails u u n j+(z-u)*tails u z n (j+1) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp only [tails] <;> apply Bridge.ext <;> simp <;> grind
  | succ n ih =>
    cases j with
    | zero =>
      rw [tailBase,tailBase,pow,pow,tails,tailBase]
      have h := ih 0
      rw [tailBase,tailBase] at h
      rw [show pow u n=pow z n-(z-u)*tails u z n 1 by
        rw [h]; apply Bridge.ext <;> simp <;> grind]
      apply Bridge.ext <;> simp <;> grind
    | succ j =>
      simp only [tails]
      have a := ih j
      have b := ih (j+1)
      have h := congrArg C.re a
      have k := congrArg C.im a
      have v := congrArg C.re b
      have w := congrArg C.im b
      simp at h k v w
      apply Bridge.ext <;> simp <;> grind

theorem tailOne (u : C R) (n : Nat) :
    tails u u (n+1) 1=real ((n+1:Nat):R)*pow u n := by
  induction n with
  | zero =>
    simp only [tails,pow,Semiring.natCast_succ,Semiring.natCast_zero]
    apply Bridge.ext <;> simp <;> grind
  | succ n ih =>
    rw [tails,ih,tailBase,pow,Semiring.natCast_succ]
    apply Bridge.ext <;> simp <;> grind

theorem tailBound (h : 1+mag z₀≤B) (k : mag z₁≤B)
    (n j : Nat) : mag (tails z₀ z₁ n j)≤B^n := by
  have t : 0≤B := le_trans (magNN _) k
  induction n generalizing j with
  | zero =>
    cases j <;> simp only [tails,Semiring.pow_zero]
    · rw [magReal zero_le_one]; exact le_refl _
    rw [magReal (le_refl _)]; exact zero_le_one
  | succ n ih =>
    cases j with
    | zero =>
      rw [tailBase,magPow]
      exact powWeak (magNN _) k _
    | succ j =>
      rw [tails,Semiring.pow_succ]
      apply le_trans (magAdd _ _)
      rw [magMul]
      have := mul_le_mul_of_nonneg_left (ih (j+1)) (magNN z₀)
      have := mul_le_mul_of_nonneg_right h (High.pow_nn t n)
      have := ih j
      grind

end Prism
