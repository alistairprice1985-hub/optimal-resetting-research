import LatticeEval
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

def delayMap (a : R) (z : C R) := phi a (real 0-z)

theorem Ydisk (l : norm a<1) (q : mag z≤1) : mag (delayMap a z)≤1 :=
  phiDisk l (by rw [Pole.magNeg];exact q)

theorem Yrelation (l : norm a<1) (q : mag z≤1) :
    delayMap a z*denom a (real 0-z)=real a+(real 0-z) :=
  phiEq l (by rw [Pole.magNeg];exact q)

theorem stageRemainder (l : norm a<1) (q : mag z≤1) (b : R) (p : Nat → R) (N : Nat) :
    real b+delayMap a z*valP (trim a p) (N+1) z-valP (trim a (sectionAt a b p)) (N+1) z=
      (delayMap a z-real a)*(pow z N*real (p N)) := by
  rw [evalStage,evalTrim,evalStep]
  have r := congrArg (fun w => w*valP p N z) (Yrelation l q)
  have u := congrArg C.re r
  have v := congrArg C.im r
  apply Bridge.ext <;> simp only [denom,addRe,addIm,subRe,subIm,mulRe,mulIm,realRe,realIm] at u v ⊢ <;> grind

theorem waveCap (l : norm a<1) (p : Nat → R) (m : Nat) :
    ∃ M,0<M ∧ ∀ N,norm (wave a p m N)≤M := by
  let d := 1-a^2
  have i : 0<d := cSquare l
  let b := d⁻¹*energy p m
  have j : 0≤b := mul_nonneg (le_of_lt (inv_pos_iff.mpr i)) (energyNN p m)
  have e : d*b=energy p m := by
    unfold b;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show d≠0 by grind),Semiring.one_mul]
  refine ⟨1+b,by grind,?_⟩
  intro N
  have h := contraction a p m (N+1)
  rw [energyStep] at h
  have u : energy (wave a p m) N+(wave a p m N)^2≤b := by
    apply (mul_le_mul_iff_of_pos_left i).mp
    rw [e];exact h
  apply sq_le (by grind)
  rw [absSq]
  have := sq_nonneg (a:=b)
  have := energyNN (wave a p m) N
  grind

#print axioms stageRemainder

end Optical.Lattice
