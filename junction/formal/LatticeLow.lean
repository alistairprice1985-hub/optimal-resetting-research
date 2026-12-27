import LatticeClock
import LatticeCost
import LatticeLinearity
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem tailFormula (a : R) (h : stop (m+1) p) (k : Nat) :
    let y := wave a (accum (drop p) m) m
    synth a p (m+1) (k+1)= -(1-a)*(y (k+1)+y k) := by
  let b := accum (drop p) m
  have q : drop p=(fun i => b i-drop b i) := by
    funext i;unfold b accum drop;dsimp only
    rw [show partialSum (fun j => p (j+1)) (i+1)=partialSum (fun j => p (j+1)) i+p (i+1) from rfl]
    grind
  have e (i : Nat) : wave a (drop p) m i=wave a b m i-wave a (drop b) m i := by
    rw [q];exact minus a _ _ _ _
  have := step a (accumStop h.dropUp) k
  rw [synthStep,e,e]
  dsimp only;unfold b at *;grind

theorem adjEnergy (x : Nat → R) (N : Nat) :
    energy (fun i => x (i+1)+x i) N ≤ 2*energy (drop x) N+2*energy x N := by
  induction N with
  | zero => simp only [energy,partialSum];grind
  | succ n ih =>
    have := sq_nonneg (a:=x (n+1)-x n)
    simp only [energyStep]
    unfold drop at *
    grind

theorem low (c : Clock a h n) (g : Size p m n γ) (N : Nat) :
    energy (drop (synth a p m)) N≤32*(h*(n:R))*γ^2 := by
  have r := mul_nonneg (le_of_lt c.scale) (sq_nonneg (a:=γ))
  cases m with
  | zero =>
    have w (k : Nat) : synth a p 0 (k+1)=0 := by rw [synth,trim,wave];grind
    have b : energy (drop (synth a p 0)) N=0 := by
      induction N with
      | zero => rfl
      | succ i ih => rw [energyStep,ih,drop,w];grind
    rw [b];grind
  | succ m =>
    let f := wave a (accum (drop p) m) m
    have v := adjEnergy f N
    have u := energyTail f N
    have t := energyStep f N
    have := sq_nonneg (a:=f 0)
    have := sq_nonneg (a:=f N)
    have q : energy (drop (synth a p (m+1))) N≤4*(1-a)^2*energy f (N+1) := by
      have y : energy (drop (synth a p (m+1))) N=(1-a)^2*energy (fun i => f (i+1)+f i) N := by
        unfold energy
        rw [←Count.sum_scale]
        apply congrArg (fun p : Nat → R => partialSum p N)
        funext i
        have b := tailFormula a g.support i
        change synth a p (m+1) (i+1)= -(1-a)*(f (i+1)+f i) at b
        rw [drop,b];grind
      rw [y]
      have := mul_le_mul_of_nonneg_left (show energy (fun i => f (i+1)+f i) N≤4*energy f (N+1) by grind)
        (sq_nonneg (a:=1-a));grind
    have w := contraction a (accum (drop p) m) m (N+1)
    have o := mul_le_mul_of_nonneg_right c.discount (energyNN f (N+1))
    have e := g.energy
    rw [energyTail] at e
    have j := g.width
    rw [Semiring.natCast_succ] at j
    have d := mul_le_mul_of_nonneg_left (sq_nonneg (a:=p 0)) (cast_nn (R:=R) n)
    have x := YLow.product (cast_nn (R:=R) m) (cast_nn (R:=R) m)
      (by grind : (m:R)≤2*(n:R)) (by grind : (m:R)≤2*(n:R))
    have := mul_le_mul_of_nonneg_right x (energyNN (drop p) m)
    have := mul_le_mul_of_nonneg_left (show (n:R)*energy (drop p) m≤γ^2 by grind) (cast_nn n)
    have := accumEnergy (drop p) m
    have b : (1-a^2)*energy f (N+1)≤4*(n:R)*γ^2 := by unfold f;grind
    have := mul_le_mul_of_nonneg_left b (le_of_lt c.pos)
    grind

#print axioms low

end Optical.Lattice
