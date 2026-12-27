import VariationLimit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
def cov (a b : Nat→R) (n : Nat) :=
  partialSum (weighted a) n * partialSum b n - partialSum a n * partialSum (weighted b) n

theorem fresh (bp : ∀ i,0<b i) (h : ∀ i,a i=v i*b i)
    (up : ∀ i j,i≤j → t*v i≤t*v j) (m n : Nat) (l : m≤n) :
    0≤t*((weighted a n)*partialSum b m+partialSum (weighted a) m*b n-
      a n*partialSum (weighted b) m-partialSum a m*weighted b n) := by
  induction m with
  | zero => simp only [partialSum];grind
  | succ m ih =>
    have w := ih (by omega)
    have l' : m≤n := by omega
    have y := natCast_le_natCast_of_le (R:=R) m n l'
    have j := up m n l'
    have u := mul_nonneg (mul_nonneg (show 0≤(n:R)-m by grind)
      (show 0≤t*v n-t*v m by grind)) (le_of_lt (mul_pos (bp m) (bp n)))
    rw [partialSum,partialSum,partialSum,partialSum]
    unfold weighted at *
    rw [h n,h m]
    rw [h n] at w
    grind

theorem ascending (bp : ∀ i,0<b i) (h : ∀ i,a i=v i*b i)
    (up : ∀ i j,i≤j → t*v i≤t*v j) (n : Nat) : t*cov a b n≤t*cov a b (n+1) := by
  have j := fresh bp h up n n (le_refl _)
  unfold cov
  simp only [partialSum]
  unfold weighted at *
  grind

theorem strictCov (bp : ∀ i,0<b i) (h : ∀ i,a i=v i*b i)
    (i : t*v 0<t*v 1) : 0<t*cov a b 2 := by
  have j := mul_pos (show 0<t*v 1-t*v 0 by grind) (mul_pos (bp 1) (bp 0))
  simp only [cov,partialSum,weighted,Semiring.natCast_succ,Semiring.natCast_zero,h]
  grind
open Correct
theorem signed (bp : ∀ i,0<b i) (h : ∀ i,a i=v i*b i)
    (up : ∀ i j,i≤j → t*v i≤t*v j) (i : t*v 0<t*v 1)
    (la : Lim (partialSum a) x) (lb : Lim (partialSum b) y)
    (da : Lim (partialSum (weighted a)) u) (db : Lim (partialSum (weighted b)) w) :
    0<t*(u*y-x*w) := by
  have p := (Lim.const t).mul ((da.mul lb).sub (la.mul db))
  apply lt_of_lt_of_le (strictCov bp h i)
  apply (Lim.const _).le p
  refine ⟨2,?_⟩
  intro n hn
  change t*cov a b 2 ≤ t*cov a b n
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n+1=2
    · rw [e];exact le_refl _
    exact le_trans (ih (by omega)) (ascending bp h up n)
end Variation
