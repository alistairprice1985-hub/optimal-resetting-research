import ReflectPrimitive
import ReflectDen
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


def blend (a d p : R) (f:R → R) :=
  3*f (a+1)+f (d+1)+f (d+p)-f (a+p)-2*(f a+f d)

def weight (a d : R) (i:Nat) := a^(2*i)+d^(2*i)

theorem weightPos (h : 0<a) (d:R) (i:Nat) : 0<weight a d i := by
  have := power_pos h (2*i);have := evenPos d i;unfold weight;grind

theorem secondEq (n:Nat) (x:R) :
    ((n+1:Nat):R)*((n+2:Nat):R)*second n x=x^(n+2) := by
  have a : ((n+1:Nat):R)≠0 := by have := cast_pos (R:=R) n;grind
  have b₀ : ((n+2:Nat):R)≠0 := by have := cast_pos (R:=R) (n+1);grind
  unfold second first
  rw [show ((n+1:Nat):R)*((n+2:Nat):R)*(((n+1:Nat):R)⁻¹*(((n+2:Nat):R)⁻¹*x^(n+2)))=
    (((n+1:Nat):R)*((n+1:Nat):R)⁻¹)*(((n+2:Nat):R)*((n+2:Nat):R)⁻¹)*x^(n+2) by grind,
    Field.mul_inv_cancel a,Field.mul_inv_cancel b₀,Semiring.one_mul,Semiring.one_mul]

theorem numEq (a d p:R) (n:Nat) :
    ((n+1:Nat):R)*((n+2:Nat):R)*blend a d p (second n)=num a d p (n+2) := by
  unfold blend num
  have := secondEq n (a+1)
  have := secondEq n (d+1)
  have := secondEq n (d+p)
  have := secondEq n (a+p)
  have := secondEq n a
  have := secondEq n d
  grind

theorem blendEq (h : 0<a) (d p:R) (i:Nat) :
    blend a d p (second (2*i))=2*weight a d i*ratio a d p (2*i+2) := by
  have e₀ : den a d (2*i+2)*ratio a d p (2*i+2)=num a d p (2*i+2) :=
    divSolve (denPos h d i) _
  have f₀ : den a d (2*i+2)=((2*i+1:Nat):R)*((2*i+2:Nat):R)*(2*weight a d i) := by
    unfold weight den
    rw [show 2*i+2-2=2*i by omega,Semiring.natCast_succ (2*i+1)];grind
  rw [f₀,←numEq,Semiring.mul_assoc] at e₀
  have v := mul_pos (cast_pos (R:=R) (2*i)) (cast_pos (R:=R) (2*i+1))
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left v).mp <;> grind

theorem expand (h : 0<a) (d p B C:R) (i:Nat) :
    blend a d p (total (2*i) 1 B C)=
      2*(weight a d (i+2)*ratio a d p (2*i+6)-
        B*weight a d (i+1)*ratio a d p (2*i+4)+C*weight a d i*ratio a d p (2*i+2)) := by
  have j := blendEq h d p (i+2)
  have l := blendEq h d p (i+1)
  have t := blendEq h d p i
  rw [show 2*(i+2)=2*i+4 by omega] at j
  rw [show 2*(i+1)=2*i+2 by omega] at l
  unfold blend at j l t ⊢
  unfold total;grind

theorem flatten (d₀ : d=t ∨ d= -t) (s : quart (2*i) 1 B C a+quart (2*i) 1 B C t=0) :
    weight a d (i+2)-B*weight a d (i+1)+C*weight a d i=0 := by
  have z (j:Nat) : d^(2*j)=t^(2*j) := by
    rcases d₀ with g|g
    · rw [g]
    rw [g,powEven]
  unfold weight
  rw [z,z,z,show 2*(i+2)=2*i+4 by omega,show 2*(i+1)=2*i+2 by omega,
    Semiring.pow_add a (2*i) 4,Semiring.pow_add t (2*i) 4,
    Semiring.pow_add a (2*i) 2,Semiring.pow_add t (2*i) 2]
  unfold quart at s;grind

#print axioms expand
end Reflect
