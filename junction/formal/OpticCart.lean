import OpticFinal
import BrouwerBasic
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Brouwer
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
variable {F : (Nat → R) → Stage R} {m : Nat}
variable {a b : (Nat → R) → R} {f g : (Nat → R) → C R}
structure Cart (n : Nat) (A : (Nat → R) → Prop) (f : (Nat → R) → C R) : Prop where
  re : Scalar n A (fun X => (f X).re)
  im : Scalar n A (fun X => (f X).im)
namespace Cart
theorem scalar (h : Scalar n A a) : Cart n A (fun X => real (a X)) := ⟨h,Scalar.const 0⟩
theorem const (z : C R) : Cart n A (fun _ => z) := ⟨Scalar.const z.re,Scalar.const z.im⟩
theorem add (h : Cart n A f) (l : Cart n A g) : Cart n A (fun X => f X+g X) :=
  ⟨h.re.add l.re,h.im.add l.im⟩
theorem sub (h : Cart n A f) (l : Cart n A g) : Cart n A (fun X => f X-g X) :=
  ⟨h.re.sub l.re,h.im.sub l.im⟩
theorem mul (h : Cart n A f) (l : Cart n A g) : Cart n A (fun X => f X*g X) :=
  ⟨(h.re.mul l.re).sub (h.im.mul l.im),(h.re.mul l.im).add (h.im.mul l.re)⟩
theorem quot (h : Cart n A f) (l : Cart n A g) (z : ∀ X,A X → 0<mag (g X)) :
    Cart n A (fun X => Pole.quot (f X) (g X)) := by
  have t : Scalar n A (fun X => (sqn (g X))⁻¹) := by
    apply ((l.re.pow 2).add (l.im.pow 2)).inv
    intro X e
    have j := square (z X e)
    rw [magSq] at j;grind
  exact ⟨((h.re.mul l.re).add (h.im.mul l.im)).mul t,((h.im.mul l.re).sub (h.re.mul l.im)).mul t⟩
theorem val (h : ∀ i,Scalar n A (fun X => P X i)) (m : Nat) (z : C R) :
    Cart n A (fun X => valP (P X) m z) := by
  induction m generalizing P with
  | zero => exact const (real 0)
  | succ m ih => exact (scalar (h 0)).add ((const z).mul (ih (P:=fun X => drop (P X)) (fun i => h (i+1))))
end Cart
#print axioms Cart.quot
end Optical
