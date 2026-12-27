import RobustTrace
import DiskPartition
import BrouwerCube
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}


theorem mul (l : 0≤x) (k : 0≤y) (a : x≤X) (b : y≤Y) : x*y≤X*Y :=
  le_trans (mul_le_mul_of_nonneg_right a k) (mul_le_mul_of_nonneg_left b (le_trans l a))

theorem square (l : 0≤x) (k : x≤y) : x^2≤y^2 := by have := mul l l k k;grind

theorem psq (p : 0<x) : 0<x^2 := by have := mul_pos p p;grind

theorem sqStrict (p : 0<x) (l : x<y) : x^2<y^2 := by
  have := mul_pos (show 0<y-x by grind) (show 0<y+x by grind); grind

/-- N here is the square of the depth multiplier in the paper.
    Z i is the outer length of window i, Z (i+1) its inner length. -/
structure Scales (k : Nat) (b K q N : R) (Z : Nat → R) : Prop where
  count : 1≤k
  depth : N=1024*q
  barrier : 2≤q
  left : 0<b
  small : 2*b≤1
  speed : 1≤K
  pos : ∀ i, 0<Z i
  start : Z 0=b
  ratio : ∀ i, 4*N*Z (i+1)=Z i
  paid : 1≤K*(Z k)^2

theorem scales (l : 1≤k) (p : 0<b) (h : 2*b≤1) (s : 1≤K) (v : 2≤q)
    (budget : (4096*q)^(2*k)≤K*b^2) :
    ∃ Z, Scales k b K q (1024*q) Z := by
  have m : 0<4096*q := by grind
  let Z := fun i:Nat => ((4096*q)^i)⁻¹*b
  have z (i:Nat) : 0<Z i := mul_pos (inv_pos_iff.mpr (power_pos m i)) p
  have a (i:Nat) : (4096*q)^i*Z i=b := by
    unfold Z
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show (4096*q)^i≠0 by
      have := power_pos m i;grind),Semiring.one_mul]
  refine ⟨Z,l,rfl,v,p,h,s,z,?_,?_,?_⟩
  · have := a 0; rw [Semiring.pow_zero,Semiring.one_mul] at this;exact this
  · intro i
    have := a (i+1)
    rw [Semiring.pow_succ] at this
    have j := a i
    apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left (power_pos m i)).mp <;> grind
  apply (mul_le_mul_iff_of_pos_left (psq (power_pos m k))).mp
  have j := congrArg (fun x:R => K*x^2) (a k)
  rw [show 2*k=k+k by omega,Semiring.pow_add] at budget
  grind

namespace Scales
variable (p : Scales k b K q N Z)
include p

theorem big : 2048≤N := by have := p.depth;have := p.barrier;grind
theorem np : 0<N := by have := p.big;grind
theorem kp : 0<K := by have := p.speed;grind

theorem drop (i : Nat) : Z (i+1)<Z i := by
  have j := mul_le_mul_of_nonneg_right p.big (le_of_lt (p.pos (i+1)))
  have := p.pos (i+1);have := p.ratio i;grind

theorem down (l : i≤j) : Z j≤Z i := by
  induction l with
  | refl => exact le_refl _
  | @step t _ ih => exact le_trans (le_of_lt (p.drop t)) ih

theorem bound (i : Nat) : Z i≤b := by
  have := p.down (Nat.zero_le i);rw [p.start] at this;exact this

theorem cover (l : i≤k) : 1≤K*(Z i)^2 :=
  le_trans p.paid (mul_le_mul_of_nonneg_left (square (le_of_lt (p.pos _)) (p.down l)) (le_of_lt p.kp))

theorem deposit : (4*N)^2≤K*b^2 := by
  have := mul_le_mul_of_nonneg_left (p.cover p.count) (sq_nonneg (a:=4*N))
  rw [←p.start,←p.ratio 0];grind

theorem floor : N≤K := by
  have f := square (le_of_lt p.left) (show b≤1 by have := p.small;grind)
  have := mul_le_mul_of_nonneg_left f (le_of_lt p.kp)
  have := mul_le_mul_of_nonneg_right p.big (le_of_lt p.np)
  have := p.deposit;have := p.big; grind
end Scales
#print axioms scales
end Robust
