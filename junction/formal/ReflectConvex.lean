import ReflectCalc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


def fall (R:Type) [Field R] (n:Nat) : R := 2*(n:R)*(2*(n:R)-1)
def mark (A B C:R) (n:Nat) := A-B*fall R n+C*fall R n*fall R (n-1)

theorem fallPos (n:Nat) : 0<fall R (n+1) := by
  unfold fall;rw [Semiring.natCast_succ]
  have := cast_nn (R:=R) n; exact mul_pos (by grind) (by grind)

theorem markEq (A B C:R) (n:Nat) : mark A B C n=A-B*(2*(n:R)*(2*(n:R)-1))+
    C*(2*(n:R)*(2*(n:R)-1))*((2*(n:R)-2)*(2*(n:R)-3)) := by
  unfold mark fall
  cases n with
  | zero => simp only [Semiring.natCast_zero];grind
  | succ n => rw [show n+1-1=n by omega,Semiring.natCast_succ];grind

theorem stepMark (v : 0<C) (l : mark A B C n<mark A B C (n+1)) :
    mark A B C (n+1)<mark A B C (n+2) := by
  have p := cast_nn (R:=R) n
  have h : 0<8*(n:R)+2 := by grind
  have i := mul_pos (show 0<8*(n:R)+10 by grind) (show 0<mark A B C (n+1)-mark A B C n by grind)
  have t := sq_nonneg (a:=(n:R))
  have j := mul_nonneg p t
  have u := mul_pos v (show (0:R)<1024*(n:R)^3+1536*(n:R)^2+320*(n:R)+48 by grind)
  apply (mul_lt_mul_iff_of_pos_left h).mp
  simp only [markEq,Semiring.natCast_succ] at i ⊢
  grind

theorem noMark (v : 0<C) (i₀ : i<j) (j₀ : j<k) (u : mark A B C i<0)
    (y : 0<mark A B C j) (l : mark A B C k<0) : False := by
  have a (m : Nat) (q₀ : i≤m) (q₁ : mark A B C i<mark A B C m) :
      mark A B C m<mark A B C (m+1) := by
    induction q₀ with
    | refl => grind
    | @step n _ ih =>
      apply stepMark v
      by_cases x : mark A B C i<mark A B C n
      · exact ih x
      grind
  have b₀ (m:Nat) (h:j≤m) : 0<mark A B C m := by
    induction h with
    | refl => exact y
    | @step n h ih => exact lt_trans ih (a n (Nat.le_trans (Nat.le_of_lt i₀) h) (lt_trans u ih))
  have := b₀ k (by omega);grind
#print axioms noMark
end Reflect
