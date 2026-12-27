import CorrectRemainder
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Moments
variable {a b : Nat → R} {r x y : R} {m n : Nat}
def con (a b : Nat → R) : Nat → R
  | 0 => a 0*b 0
  | n+1 => a 0*b (n+1)+con (shift a) b n

theorem cn (p : ∀ i, 0 ≤ a i) (q : ∀ i, 0 ≤ b i) (n : Nat) : 0 ≤ con a b n := by
  induction n generalizing a with
  | zero => exact mul_nonneg (p 0) (q 0)
  | succ n ih =>
    have := ih (a:=shift a) (fun i => p _)
    have := mul_nonneg (p 0) (q (n+1))
    rw [con];grind

theorem sc (a b : Nat → R) (n : Nat) :
    Moments.partialSum (con a b) (n+1) = a 0*Moments.partialSum b (n+1)+Moments.partialSum (con (shift a) b) n := by
  induction n with
  | zero => simp only [Moments.partialSum,con];grind
  | succ n ih => rw [Moments.partialSum,ih,show Moments.partialSum b (n+2) = Moments.partialSum b (n+1)+b (n+1) from rfl,show Moments.partialSum (con (shift a) b) (n+1)=Moments.partialSum (con (shift a) b) n + con (shift a) b n from rfl,con];grind

theorem ps (p : ∀ i, 0 ≤ a i) (u : m ≤ n) : Moments.partialSum a m ≤ Moments.partialSum a n :=
  High.monot (fun i => by change Moments.partialSum a i ≤ Moments.partialSum a i+a i;have := p i;grind) u

theorem boundsC (p : ∀ i, 0 ≤ a i) (q : ∀ i, 0 ≤ b i) (m n : Nat) :
    Moments.partialSum a m*Moments.partialSum b n ≤ Moments.partialSum (con a b) (m+n) ∧
    Moments.partialSum (con a b) m ≤ Moments.partialSum a m*Moments.partialSum b m := by
  induction m generalizing a with
  | zero =>
    have := Count.sum_nn (n:=n) (fun i _ => cn p q i)
    simp only [Nat.zero_add,Moments.partialSum];grind
  | succ m ih =>
    have j := ih (a:=shift a) (fun i => p _)
    have l := mul_le_mul_of_nonneg_left (ps q (show n≤m+n+1 by omega)) (p 0)
    have h := mul_le_mul_of_nonneg_left (ps q (show m≤m+1 by omega))
      (Count.sum_nn (x:=shift a) (n:=m) (fun i _ => p _))
    rw [show m+1+n=m+n+1 by omega,sc,sc,Count.sum_head a m]
    unfold shift at *
    grind

theorem distribute (a b : Nat → R) (r : R) :
    term (con a b) r=con (term a r) (term b r) := by
  funext n
  have u (n : Nat) (a b : Nat → R) (s : R) :
      s*con a b n = con (fun i => s*a i) b n := by
    induction n generalizing a with
    | zero => rw [con,con];grind
    | succ n ih =>
      have := ih (shift a)
      rw [con,con]; unfold shift at *; grind
  induction n generalizing a with
  | zero => simp only [term,con,Semiring.pow_zero];grind
  | succ n ih =>
    have h : shift (term a r)=fun i => r*term (shift a) r i := by
      funext x;simp only [term,shift,Semiring.pow_succ];grind
    change con a b (n+1)*r^(n+1)=_
    rw [con,con,h,←u,←ih]
    unfold term;rw [Semiring.pow_zero,Semiring.pow_succ];grind

#print axioms boundsC
#print axioms distribute
end Correct
