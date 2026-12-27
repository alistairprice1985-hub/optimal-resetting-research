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

/-- A scale-free form of the weighted sum estimate. It will also allow
    rough cutoff polynomials to be decomposed into smoother pieces. -/
theorem discreteProduct (f : Nat → R) (N : Nat) (j : 0<γ)
    (g : energy f N*energy (weighted f) N≤1024*γ^4) :
    cost f N≤13*γ := by
  by_cases b : energy f N=0
  · have y := costSq f N
    rw [b,Semiring.mul_zero] at y
    apply sq_le (by grind)
    exact le_trans y sq_nonneg
  have e : 0<energy f N := by have := energyNN f N;grind
  let u := (64*γ^2)⁻¹*energy f N
  have d : 0<64*γ^2 := by have := mul_pos j j;grind
  have l : 0<u := mul_pos (inv_pos_iff.mpr d) e
  have r : 64*γ^2*u=energy f N := by
    unfold u;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show 64*γ^2≠0 by grind),Semiring.one_mul]
  rw [←r] at g
  have k : u*energy (weighted f) N≤16*γ^2 := by
    apply (mul_le_mul_iff_of_pos_left d).mp
    grind
  have := mul_le_mul_of_nonneg_left k (le_of_lt l)
  have := weightedSum l f γ N
  have y := mul_nonneg (mul_nonneg (le_of_lt l) (sq_nonneg (a:=γ)))
    (le_of_lt (inv_pos_iff.mpr (show 0<1+u*(N:R) by
        have := mul_nonneg (le_of_lt l) (cast_nn N);grind)))
  apply (mul_le_mul_iff_of_pos_left (mul_pos l j)).mp
  grind

theorem slopeEnergy (a : R) (hp : stop m p) (N : Nat) :
    (1-a^2)*energy (weighted (drop (synth a p m))) N≤energy (weight a p) m := by
  have e : energy (wave a (weight a p) m) N=energy (weighted (drop (synth a p m))) N := by
    unfold energy
    apply congrArg (fun p : Nat → R => partialSum p N)
    funext i
    rw [derivative a hp];unfold weighted drop;grind
  rw [←e];exact contraction a _ _ _

theorem levelEnergy (a : R) (ha : 0≤a) (v : a<1) (hp : stop (m+1) p) (N : Nat) :
    (1+a)*energy (drop (synth a p (m+1))) N≤4*(1-a)*energy (accum (drop p) m) m := by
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
      have b := tailFormula a hp i
      change synth a p (m+1) (i+1)= -(1-a)*(f (i+1)+f i) at b
      rw [drop,b];grind
    rw [y]
    have := mul_le_mul_of_nonneg_left (show energy (fun i => f (i+1)+f i) N≤4*energy f (N+1) by grind)
      (sq_nonneg (a:=1-a));grind
  have w := contraction a (accum (drop p) m) m (N+1)

  apply (mul_le_mul_iff_of_pos_left (show 0<1-a by grind)).mp
  have := mul_le_mul_of_nonneg_left q (show 0≤1-a^2 by
    have := mul_pos (show 0<1-a by grind) (show 0<1+a by grind);grind)
  have y := mul_le_mul_of_nonneg_left w (sq_nonneg (a:=1-a))
  unfold f at *
  grind

#print axioms discreteProduct
#print axioms levelEnergy

end Optical.Lattice
