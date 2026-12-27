import Lattice
import BrouwerBasic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

open Brouwer
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}

/-- Each output coefficient is a finite linear expression in the
    input coordinates. The coefficients themselves may be parametrized. -/
theorem waveContinuous (a : R) (h : ∀ i,i<m → Scalar n A (fun X => P X i)) (k : Nat) :
    Scalar n A (fun X => wave a (P X) m k) := by
  induction m generalizing P k with
  | zero => exact Scalar.const 0
  | succ m ih =>
    have t (k : Nat) := ih (P:=fun X => drop (P X)) (fun i l => h (i+1) (by omega)) k
    have u := Scalar.const (n:=n) (A:=A) a
    induction k with
    | zero => exact (h 0 (by omega)).add (u.mul (t 0))
    | succ k j => exact ((u.mul j).add (u.mul (t (k+1)))).sub (t k)

theorem continuous (a : R) (h : ∀ i,i<m → Scalar n A (fun X => P X i)) (k : Nat) :
    Scalar n A (fun X => synth a (P X) m k) := by
  cases k with
  | zero => exact waveContinuous a h 0
  | succ k => exact (waveContinuous a h (k+1)).sub ((Scalar.const a).mul (waveContinuous a h k))

theorem coordinate (a : R) (A : (Nat → R) → Prop) (m k : Nat) :
    Scalar m A (fun X => synth a X m k) :=
  continuous (P:=fun X => X) a (fun i l => Scalar.coord i l) k

#print axioms continuous

end Optical.Lattice
