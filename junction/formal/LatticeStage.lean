import OpticCombine
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

/-- A single lossless section with an initial displacement b. -/
def sectionAt (a b : R) (x : Nat → R) : Nat → R
  | 0 => b+a*x 0
  | k+1 => a*sectionAt a b x k + a*x (k+1) - x k

/-- Coefficients of P((a−z)/(1−az))/(1−az). -/
def wave (a : R) (p : Nat → R) : Nat → Nat → R
  | 0 => fun _ => 0
  | m+1 => sectionAt a (p 0) (wave a (drop p) m)

/-- Multiply by 1−az. -/
def trim (a : R) (x : Nat → R) : Nat → R
  | 0 => x 0
  | k+1 => x (k+1)-a*x k

def synth (a : R) (p : Nat → R) (m : Nat) := trim a (wave a p m)

def energy (x : Nat → R) (m : Nat) := partialSum (fun i => (x i)^2) m

theorem energyNN (x : Nat → R) (m : Nat) : 0≤energy x m :=
  Count.sum_nn (fun _ _ => sq_nonneg)

theorem energyTail (x : Nat → R) (m : Nat) :
    energy x (m+1)=(x 0)^2+energy (drop x) m :=
  Count.sum_head _ _

theorem energyStep (x : Nat → R) (m : Nat) :
    energy x (m+1)=energy x m+(x m)^2 := rfl

theorem stageEnergy (a b : R) (x : Nat → R) (N : Nat) :
    let y := sectionAt a b x
    (1-a^2)*energy y (N+1)+(a*y N-x N)^2=b^2+(1-a^2)*energy x (N+1) := by
  dsimp only
  induction N with
  | zero => simp only [energy,partialSum,sectionAt];grind
  | succ N ih =>
    rw [energyStep,energyStep x (N+1),sectionAt];grind

theorem contraction (a : R) (p : Nat → R) (m N : Nat) :
    (1-a^2)*energy (wave a p m) N≤energy p m := by
  induction m generalizing p with
  | zero =>
    have y : energy (wave a p 0) N=0 := by
      induction N with
      | zero => rfl
      | succ n ih => rw [energyStep,ih,wave];grind
    rw [y]; unfold energy;rw [partialSum];grind
  | succ m ih =>
    cases N with
    | zero =>
      rw [show energy (wave a p (m+1)) 0=0 from rfl,Semiring.mul_zero]
      exact energyNN _ _
    | succ k =>
      have := ih (drop p)
      have e := stageEnergy a (p 0) (wave a (drop p) m) k
      dsimp only at e
      have := sq_nonneg (a:=a*sectionAt a (p 0) (wave a (drop p) m) k-wave a (drop p) m k)
      rw [wave,energyTail p m];grind

theorem synthStep (a : R) (p : Nat → R) (m k : Nat) :
    synth a p (m+1) (k+1)=a*wave a (drop p) m (k+1)-wave a (drop p) m k := by
  rw [synth,trim,wave,sectionAt];grind

#print axioms contraction

end Optical.Lattice
