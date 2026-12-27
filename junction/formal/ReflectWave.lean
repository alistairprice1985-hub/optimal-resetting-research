import ReflectLane
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


def tri (A B C c:R) (n:Nat) (z:R) := A*wave c n z + (-B)*lift (wave c) n z+
    C*lift (lift (wave c)) n z

theorem triTower (A₀ : 0<A) (B C c : R) : Tower (tri A B C c) := by
  apply ((((waveLane c).scaled A).add ((waveLane c).lifted.scaled (-B))).add
    ((waveLane c).lifted.lifted.scaled C)).tower
  intro x
  unfold lift wave fall
  simp only [Semiring.natCast_zero,Nat.mul_zero,Semiring.pow_zero]
  grind

theorem waveAt (c:R) (n:Nat) : wave c n 0=2*c^(2*n) := by
  unfold wave;rw [show c+0=c by grind,show c-0=c by grind];grind

theorem liftAt (c:R) (n:Nat) : lift (wave c) n 0*c^2=2*fall R n*c^(2*n) := by
  unfold lift
  rw [waveAt]
  cases n with
  | zero => unfold fall;rw [Semiring.natCast_zero];grind
  | succ n =>
    rw [show n+1-1=n by omega,show 2*(n+1)=2*n+2 by omega,Semiring.pow_add];grind

theorem liftTwice (c:R) (n:Nat) :
    lift (lift (wave c)) n 0*c^4=2*fall R n*fall R (n-1)*c^(2*n) := by
  unfold lift
  rw [waveAt]
  cases n with
  | zero => unfold fall;rw [Semiring.natCast_zero];grind
  | succ n =>
    cases n with
    | zero => unfold fall;rw [show 0+1-1=0 by omega,Semiring.natCast_zero];grind
    | succ n =>
      rw [show n+1+1-1-1=n by omega,show 2*(n+1+1)=2*n+4 by omega,Semiring.pow_add];grind

theorem triAt (A B C c:R) (n:Nat) :
    tri A B C c n 0*c^4=2*c^(2*n)*mark (A*c^4) (B*c^2) C n := by
  have := congrArg (fun t:R => -B*c^2*t) (liftAt c n)
  have := congrArg (fun t:R => C*t) (liftTwice c n)
  unfold tri mark
  rw [waveAt];grind

theorem noThree (hc : CompleteUnit R) (cp : 0<c) (A₀ : 0<A) (C₀ : 0<C)
    (B : R) (n:Nat) : ¬Three (tri A B C c n) := by
  intro e₀
  obtain ⟨i,j,k,l,u,_,p,q,r⟩ := (triTower A₀ B C c).three hc e₀
  have left (m:Nat) (a : tri A B C c m 0<0) :
      mark (A*c^4) (B*c^2) C m<0 := by
    have h := mul_lt_mul_of_pos_right a (power_pos cp 4)
    rw [triAt] at h
    apply (mul_lt_mul_iff_of_pos_left (show 0<2*c^(2*m) by have := power_pos cp (2*m);grind)).mp
    grind
  apply noMark C₀ l u (left i p) _ (left k r)
  have h := mul_lt_mul_of_pos_right q (power_pos cp 4)
  rw [triAt] at h
  apply (mul_lt_mul_iff_of_pos_left (show 0<2*c^(2*j) by have := power_pos cp (2*j);grind)).mp
  grind
#print axioms noThree
end Reflect
