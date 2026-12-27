import PrismMonomial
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

theorem powDist (h : 1+mag z₀≤B) (k : mag z₁≤B)
    (n : Nat) : mag (pow z₀ n-pow z₁ n)≤mag (z₀-z₁)*B^n := by
  have t : 0≤B := le_trans (magNN _) k
  induction n with
  | zero =>
    rw [pow,pow,show real (1:R)-real 1=real 0 by apply Bridge.ext <;> simp <;> grind,
      magReal (le_refl _),Semiring.pow_zero,Semiring.mul_one]
    exact magNN _
  | succ n ih =>
    rw [pow,pow,show ∀ u v : C R,u*z₀-v*z₁=z₀*(u-v)+(z₀-z₁)*v by
      intro u v; apply Bridge.ext <;> simp <;> grind]
    apply le_trans (magAdd _ _)
    rw [magMul,magMul,magPow,Semiring.pow_succ]
    have := mul_le_mul_of_nonneg_left ih (magNN z₀)
    have := mul_le_mul_of_nonneg_left (powWeak (magNN _) k n) (magNN (z₀-z₁))
    have := mul_le_mul_of_nonneg_right h (mul_nonneg (magNN (z₀-z₁)) (High.pow_nn t n))
    grind

theorem tailsDist (h : 1+mag z₀≤B) (k : 1+mag z₁≤B) (l : mag z₂≤B)
    (n j : Nat) :
    mag (tails z₀ z₁ n j-tails z₀ z₂ n j)≤mag (z₁-z₂)*B^n := by
  have t : 0≤B := le_trans (magNN _) l
  induction n generalizing j with
  | zero =>
    cases j <;> simp only [tails,show ∀ u : C R,u-u=real 0 by
      intro u; apply Bridge.ext <;> simp <;> grind,magReal (le_refl (0:R)),
      Semiring.pow_zero,Semiring.mul_one] <;> exact magNN _
  | succ n ih =>
    cases j with
    | zero =>
      rw [tailBase,tailBase]; exact powDist k l _
    | succ j =>
      simp only [tails]
      rw [show ∀ a b c d : C R,z₀*a+b-(z₀*c+d)=z₀*(a-c)+(b-d) by
        intros; apply Bridge.ext <;> simp <;> grind]
      apply le_trans (magAdd _ _)
      rw [magMul,Semiring.pow_succ]
      have := mul_le_mul_of_nonneg_left (ih (j+1)) (magNN z₀)
      have := mul_le_mul_of_nonneg_right h (mul_nonneg (magNN (z₁-z₂)) (High.pow_nn t n))
      have := ih j
      grind

end Prism
