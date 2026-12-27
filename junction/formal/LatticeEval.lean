import LatticeStage
import OpticDisk
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem evalStep (p : Nat → R) (z : C R) (N : Nat) :
    valP p (N+1) z=valP p N z+pow z N*real (p N) := by
  induction N generalizing p with
  | zero => simp only [valP,pow];apply Bridge.ext <;> simp <;> grind
  | succ n ih =>
    rw [valP,ih,valP,pow]
    unfold drop
    apply Bridge.ext <;> simp <;> grind

theorem evalLinear (a b : R) (p q : Nat → R) (z : C R) (N : Nat) :
    valP (fun i => a*p i-b*q i) N z=real a*valP p N z-real b*valP q N z := by
  induction N generalizing p q with
  | zero => simp only [valP];apply Bridge.ext <;> simp <;> grind
  | succ N ih =>
    have u : drop (fun i => a*p i-b*q i)=(fun i => a*drop p i-b*drop q i) := rfl
    simp only [valP,u,ih]
    apply Bridge.ext <;> simp <;> grind

theorem evalTrim (a : R) (p : Nat → R) (z : C R) (N : Nat) :
    valP (trim a p) (N+1) z=valP p (N+1) z-real a*z*valP p N z := by
  have j : drop (trim a p)=(fun i => 1*drop p i-a*p i) := by
    funext i; rw [drop,trim,drop];grind
  rw [valP,trim,j,evalLinear,valP]
  apply Bridge.ext <;> simp <;> grind

theorem evalStage (a b : R) (p : Nat → R) (z : C R) (N : Nat) :
    valP (trim a (sectionAt a b p)) (N+1) z=
      real b+real a*valP p (N+1) z-z*valP p N z := by
  have j : drop (trim a (sectionAt a b p))=(fun i => a*drop p i-1*p i) := by
    funext i;rw [drop,trim,sectionAt,drop];grind
  rw [valP,trim,sectionAt,j,evalLinear,valP]
  apply Bridge.ext <;> simp <;> grind

#print axioms evalStage

end Optical.Lattice
