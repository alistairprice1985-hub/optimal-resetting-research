import Lattice
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem mainEnergy (a : R) (ha : 0≤a) (v : a<1) (p : Nat → R) (m N : Nat) :
    (1-a)*energy (drop (synth a p m)) N≤4*energy p m := by
  let y := wave a p m
  have k (n : Nat) : energy (drop (synth a p m)) n≤2*energy (drop y) n+2*energy y n := by
    induction n with
    | zero => simp only [energy,partialSum];grind
    | succ n ih =>
      have g := sq_nonneg (a:=y (n+1)+a*y n)
      have i := mul_nonneg (show 0≤1-a^2 by
        have := mul_pos (show 0<1-a by grind) (show 0<1+a by grind);grind) (sq_nonneg (a:=y n))
      simp only [energyStep]
      rw [drop,synth,trim]
      change energy (drop (synth a p m)) n+(y (n+1)-a*y n)^2≤_
      have w : drop y n=y (n+1) := rfl
      grind
  have b : energy (drop (synth a p m)) N≤4*energy y (N+1) := by
    have := k N
    have := energyStep y N
    have := energyTail y N
    have := sq_nonneg (a:=y 0)
    have := sq_nonneg (a:=y N)
    grind
  have i : (1-a^2)*energy y (N+1)≤energy p m := contraction a p m (N+1)
  have := mul_le_mul_of_nonneg_left b (show 0≤1-a by grind)
  have := mul_nonneg (mul_nonneg ha (show 0≤1-a by grind)) (energyNN y (N+1))
  grind

theorem slopePoint (a : R) (p : Nat → R) (i : Nat) (h : i<m) :
    (weight a p i)^2 ≤ 2*(m:R)^2*(diff p i)^2+4*(p i)^2+
      4*(1-a)^2*(m:R)^2*(p i)^2 := by
  have s := natCast_le_natCast_of_le (R:=R) i m (by omega)
  have t := natCast_le_natCast_of_le (R:=R) (i+1) m (by omega)
  rw [Semiring.natCast_succ] at t
  have w := cast_nn (R:=R) i
  have v : 0≤(i:R)+1 := by grind
  have := mul_le_mul_of_nonneg_right (YLow.product v v t t) (sq_nonneg (a:=diff p i))
  have := mul_le_mul_of_nonneg_right (YLow.product w w s s) (sq_nonneg (a:=(1-a)*p i))
  have := sq_nonneg (a:=((i:R)+1)*diff p i-(1+(1-a)*(i:R))*p i)
  have := sq_nonneg (a:=p i-(1-a)*(i:R)*p i)
  unfold weight
  rw [Semiring.natCast_succ]
  unfold diff at *
  grind

theorem slopeUpper (a : R) (p : Nat → R) (m : Nat) :
    energy (weight a p) m≤2*(m:R)^2*energy (diff p) m+4*energy p m+
      4*(1-a)^2*(m:R)^2*energy p m := by
  suffices k : ∀ j,j≤m → energy (weight a p) j≤2*(m:R)^2*energy (diff p) j+
      4*energy p j+4*(1-a)^2*(m:R)^2*energy p j from k m (le_refl _)
  intro j t
  induction j with
  | zero => simp only [energy,partialSum];grind
  | succ j ih =>
    have := ih (by omega);have := slopePoint a p j t
    simp only [energyStep];grind

#print axioms slopeUpper

end Optical.Lattice
