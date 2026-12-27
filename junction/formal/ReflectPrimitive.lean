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


def first (n : Nat) (x:R) := ((n+1:Nat):R)⁻¹*x^(n+1)
def second (n : Nat) (x:R) := ((n+1:Nat):R)⁻¹*first (n+1) x
def quart (n : Nat) (A B C x:R) := x^n*(A*x^4-B*x^2+C)
def odd (n : Nat) (A B C x:R) := A*first (n+4) x-B*first (n+2) x+C*first n x
def total (n : Nat) (A B C x:R) := A*second (n+4) x-B*second (n+2) x+C*second n x

theorem derivFirst (n:Nat) : Smooth (first n) (fun x:R => x^n) := by
  intro a b
  apply ((D.const ((n+1:Nat):R)⁻¹).mul (dpow (affine a b) n)).eq
  intro x _
  have j := Field.inv_mul_cancel (show ((n+1:Nat):R)≠0 by have := cast_pos (R:=R) n;grind)
  have := congrArg (fun z:R => b*(a+b*x)^n*z) j
  grind

theorem derivSecond (n:Nat) : Smooth (second n) (first n (R:=R)) := by
  intro a b
  apply ((D.const ((n+1:Nat):R)⁻¹).mul (derivFirst (n+1) a b)).eq
  intro x _;unfold first;grind

theorem smoothOdd (n:Nat) (A B C:R) : Smooth (odd n A B C) (quart n A B C) := by
  intro a b
  apply ((((D.const A).mul (derivFirst (n+4) a b)).sub
    ((D.const B).mul (derivFirst (n+2) a b))).add
    ((D.const C).mul (derivFirst n a b))).eq
  intro x _
  unfold quart
  dsimp only
  rw [Semiring.pow_add,Semiring.pow_add (a+b*x) n 2];grind

theorem smoothTotal (n:Nat) (A B C:R) : Smooth (total n A B C) (odd n A B C) := by
  intro a b
  apply ((((D.const A).mul (derivSecond (n+4) a b)).sub
    ((D.const B).mul (derivSecond (n+2) a b))).add ((D.const C).mul (derivSecond n a b))).eq
  intro x _;unfold odd;grind

theorem initialOdd (n:Nat) (A B C:R) : odd n A B C 0=0 := by
  unfold odd first
  rw [Semiring.pow_succ,Semiring.pow_succ (0:R) (n+2),Semiring.pow_succ (0:R) n]
  grind

theorem initialQuart (p : 0<n) (A B C:R) : quart n A B C 0=0 := by
  cases n with
  | zero => omega
  | succ n => unfold quart;rw [Semiring.pow_succ];grind

theorem evenSecond (i:Nat) (x:R) : second (2*i) (-x)=second (2*i) x := by
  unfold second first
  rw [show 2*i+1+1=2*(i+1) by omega,powEven]

theorem evenTotal (i:Nat) (A B C x:R) : total (2*i) A B C (-x)=total (2*i) A B C x := by
  unfold total
  rw [show 2*i+4=2*(i+2) by omega,show 2*i+2=2*(i+1) by omega,evenSecond,evenSecond,evenSecond]

#print axioms smoothOdd
#print axioms smoothTotal
end Reflect
