import TaperCoeff
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

def pad (d : R) : Nat → Nat → R
  | 0 => fun _ => 0
  | k+1 => put (((k+1:Nat):R)*d) (put (((k+1:Nat):R)*d) (pad d k))

theorem padStop (d : R) (k : Nat) : stop (2*k) (pad d k) := by
  induction k with
  | zero => intro i _;rfl
  | succ k ih =>
    intro i u
    obtain ⟨j,rfl⟩ : ∃ j,i=j+1+1 := ⟨i-2,by omega⟩
    rw [pad,put,put]
    exact ih j (by omega)

theorem padInit (d : R) (k : Nat) : pad d k 0=(k:R)*d := by
  cases k with
  | zero => rw [pad,Semiring.natCast_zero];grind
  | succ k => rfl

theorem padEdge (d : R) (k : Nat) : Edge (pad d k) ((k:R)*d) (norm d) := by
  have a : norm (0:R)≤norm d := by rw [normPos (le_refl _)];exact normNN _
  constructor
  · rw [padInit,show (k:R)*d-(k:R)*d=0 by grind];exact a
  induction k with
  | zero => intro i;rw [pad,show (0:R)-0=0 by grind];exact a
  | succ k ih =>
    intro i
    rw [pad]
    cases i with
    | zero =>
      rw [put,put,put,show ((k+1:Nat):R)*d-((k+1:Nat):R)*d=0 by grind];exact a
    | succ i =>
      rw [put,put,put]
      cases i with
      | zero =>
        rw [put,padInit,Semiring.natCast_succ,show (k:R)*d-((k:R)+1)*d= -d by grind,
          minus]
        exact le_refl _
      | succ i => rw [put];exact ih i

theorem padValue (h : 0≤d) (k : Nat) (y : R) : (1-y)*read (pad d k) (2*k) y≤(k:R)*d := by
  induction k with
  | zero => rw [pad,readZero,Semiring.natCast_zero];grind
  | succ k ih =>
    rw [pad,show 2*(k+1)=2*k+1+1 by omega,readStep,show drop (put (((k+1:Nat):R)*d) (put (((k+1:Nat):R)*d) (pad d k)))=put (((k+1:Nat):R)*d) (pad d k) from rfl]
    rw [readStep]
    change (1-y)*(((k+1:Nat):R)*d+y*(((k+1:Nat):R)*d+y*read (pad d k) (2*k) y))≤_
    rw [Semiring.natCast_succ]
    have := mul_le_mul_of_nonneg_left ih (sq_nonneg (a:=y))
    have := mul_nonneg (sq_nonneg (a:=y)) h
    grind

end Optical.Taper
