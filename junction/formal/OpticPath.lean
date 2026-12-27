import OpticFraction
import OpticMobius
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
namespace Stage
def exit (f : Stage R) : Nat → Stage R
  | 0 => f
  | k+1 => f.next.exit k
def path (f : Stage R) : Nat → C R → C R → C R
  | 0,_,u => u
  | k+1,z,u => phi f.coeff (z*f.next.path k z u)
def spent (f : Stage R) : Nat → R
  | 0 => 0
  | k+1 => norm f.coeff + f.next.spent k
namespace Good
variable {f : Stage R}
theorem advanced (p : f.Good n) (k : Nat) : (f.exit k).Good n := by
  induction k generalizing f with
  | zero => exact p
  | succ k ih => exact ih p.step
theorem net (p : f.Good n) (k : Nat) :
    f.spent k+(f.exit k).budget n≤f.budget n := by
  induction k generalizing f with
  | zero => rw [spent,exit];grind
  | succ k ih => rw [spent,exit];have := ih p.step;have := p.loss;grind
theorem unitR (p : f.Good n) (l : mag z≤1) : mag (f.reflect n z)≤1 := by
  have := p.smallR l;have := p.small;grind
theorem law (p : f.Good n) (l : mag z≤1) :
    f.reflect n z=phi f.coeff (z*f.next.reflect n z) := by
  have m := cprod l (p.step.unitR l)
  apply mobius p.tiny (p.dPos l) (by grind) (p.eq l)
  rw [←p.denStep,show ∀ u v w : C R,u*v*w=u*(v*w) by intros;apply Bridge.ext <;> simp <;> grind,
    p.step.eq l,p.numStep]
theorem recovers (p : f.Good n) (l : mag z≤1) (k : Nat) :
    f.path k z ((f.exit k).reflect n z)=f.reflect n z := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [path,exit,ih p.step,←p.law l]
theorem disk (p : f.Good n) (l : mag z≤1) (k : Nat) (m : mag u≤1) :
    mag (f.path k z u)≤1 := by
  induction k generalizing f with
  | zero => exact m
  | succ k ih =>
    have v := cprod l (ih p.step)
    exact phiDisk p.tiny (by grind)
theorem realR (f : Stage R) (n : Nat) (x : R) : (f.reflect n (real x)).im=0 := by
  simp only [reflect,A,D,Pole.quot,realVal,mulIm,realIm,addIm]
  grind
theorem realPath (f : Stage R) (x : R) (k : Nat) (m : u.im=0) : (f.path k (real x) u).im=0 := by
  induction k generalizing f with
  | zero => exact m
  | succ k ih =>
    apply realPhi
    rw [mulIm,realIm,ih]
    grind
end Good
end Stage
#print axioms Stage.Good.recovers
end Optical
