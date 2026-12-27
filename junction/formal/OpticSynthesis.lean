import OpticPlan
import OpticEnergy
import Lattice
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
variable {γ : R} {m N : Nat}
open Lattice
theorem ready (hc : CompleteUnit R) (c : Clock a h n) (g : Size p m n γ)
    (tiny : 17408*γ≤1) (l : 2≤3*d) (u : d≤2) (i : 0<y) (j : y≤1) (N : Nat) :
    Plan (synth a p m) N d y := by
  have := (synthesis hc c g).1 (N+1)
  exact ⟨by grind,l,u,i,j⟩

theorem Plan.terminate (h : Plan p N d y) (l : mag z≤1) (k : Nat)
    (m : mag u≤1) (small : 16*mag z^k≤1) :
    mag (real (1+p 0)*gain ((grid p N).path k z u)-(real 1+valP p (N+1) z))≤64*mag z^k := by
  have t := h.good.high l k m small
  have w := (gridGood h.costCap).2
  have j := mul_le_mul_of_nonneg_left t (show 0≤1+p 0 by grind)
  have i := mul_le_mul_of_nonneg_right (show 1+p 0≤2 by grind)
    (show 0≤32*mag z^k by have := magNN (gain ((grid p N).path k z u)-gain ((grid p N).reflect N z));grind)
  rw [←gridValue h.costCap l,show ∀ x b : C R, real (1+p 0)*x-real (1+p 0)*b=real (1+p 0)*(x-b)
    from fun _ _ => by apply Bridge.ext <;> simp <;> grind,magMul,magReal (by grind)]
  grind

theorem approx (hc : CompleteUnit R) (c : Clock a h n) (g : Size p m n γ)
    (H : Plan (synth a p m) N d y) (l : mag z<1) (k : Nat)
    (t : mag u≤1) (small : 16*mag z^k≤1) :
    let f := synth a p m
    mag (real (1+f 0)*gain ((grid f N).path k z u)-
      (real 1+valP p m (phi a (real 0-z))))≤64*mag z^k+17*γ*(mag z)^(N+1) := by
  intro f
  have i := H.terminate (le_of_lt l) k t small
  have j := (synthesis hc c g).2 z l (N+1)
  let X := real (1+f 0)*gain ((grid f N).path k z u)
  let Y := valP p m (phi a (real 0-z))
  let W := valP f (N+1) z
  change mag (X-(real 1+W))≤_ at i
  change mag (Y-W)≤_ at j
  change mag (X-(real 1+Y))≤_
  rw [show X-(real 1+Y)=X-(real 1+W)-(Y-W) by apply Bridge.ext <;> simp <;> grind]
  exact le_trans (magSub _ _) (by grind)
#print axioms approx
end Optical
