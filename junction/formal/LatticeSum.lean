import LatticeHigh
import LatticeCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem invDiff (p : 0<d) (q : 0<a) (r : b=d+a) :
    a*(b⁻¹)^2≤d⁻¹-b⁻¹ := by
  have v : 0<b := by grind
  have e := Field.mul_inv_cancel (show d≠0 by grind)
  have f := Field.mul_inv_cancel (show b≠0 by grind)
  apply (mul_le_mul_iff_of_pos_left (mul_pos p (mul_pos v v))).mp
  have z : (b*b)*(b⁻¹)^2=1 := by
    rw [show b*b*(b⁻¹)^2=(b*b⁻¹)*(b*b⁻¹) by grind,f];grind
  rw [show d*(b*b)*(a*(b⁻¹)^2)=d*a*(b*b*(b⁻¹)^2) by grind,z,
    show d*(b*b)*(d⁻¹-b⁻¹)=d*d⁻¹*b*b-d*b*(b*b⁻¹) by grind,e,f]
  rw [r];have := sq_nonneg (a:=a)
  grind

theorem weightedPoint (a γ x : R) (p : 0<a) (k : Nat) :
    32*a*γ*norm x ≤ 256*a*γ^2*((1+a*(k:R))⁻¹-(1+a*((k+1:Nat):R))⁻¹)+
      2*x^2+2*a^2*(((k+1:Nat):R)*x)^2 := by
  let e := 1+a*((k+1:Nat):R)
  have v : 0<1+a*(k:R) := by have := mul_nonneg (le_of_lt p) (cast_nn k);grind
  have r : e=1+a*(k:R)+a := by unfold e; rw [Semiring.natCast_succ];grind
  have j := mul_le_mul_of_nonneg_left (invDiff v p r)
    (mul_nonneg (show 0≤256*a by grind) (sq_nonneg (a:=γ)))
  have y := sq_nonneg (a:=e*norm x-16*a*γ*e⁻¹)
  have z := congrArg (fun q => a*γ*norm x*q) (Field.mul_inv_cancel (show e≠0 by grind))
  have b := congrArg (fun q => e^2*q) (absSq x)
  have w : e^2*x^2≤2*x^2+2*a^2*(((k+1:Nat):R)*x)^2 := by
    have := sq_nonneg (a:=x-a*((k+1:Nat):R)*x)
    unfold e;grind
  change 32*a*γ*norm x ≤ 256*a*γ^2*((1+a*(k:R))⁻¹-e⁻¹)+2*x^2+2*a^2*(((k+1:Nat):R)*x)^2
  grind

theorem weightedSum (p : 0<a) (f : Nat → R) (γ : R) (N : Nat) :
    32*a*γ*cost f N ≤ 256*a*γ^2*(1-(1+a*(N:R))⁻¹)+
      2*energy f N+2*a^2*energy (weighted f) N := by
  induction N with
  | zero =>
    have e : ((1:R)⁻¹)=1 := by have := Field.mul_inv_cancel (a:=(1:R)) (by grind);grind
    simp only [cost,energy,partialSum,Semiring.natCast_zero,Semiring.mul_zero,Semiring.add_zero,e];grind
  | succ n ih =>
    have := weightedPoint a γ (f n) p n
    rw [costStep,energyStep,energyStep (weighted f)]
    unfold weighted at *
    grind

#print axioms weightedSum

end Optical.Lattice
