import LatticeLinearity
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem weightStart (a : R) (hp : stop (m+1) p) :
    wave a (weight a p) (m+1) 0=
      (1-a^2)*wave a (drop p) m 0+a*wave a (weight a (drop p)) m 0 := by
  rw [wave,sectionAt,weightHead,weightDrop]
  have := head a hp.dropUp
  grind

theorem weightStep (a : R) (hp : stop (m+1) p) (k : Nat) :
    wave a (weight a p) (m+1) (k+1)-a*wave a (weight a p) (m+1) k=
      (1-a^2)*wave a (drop p) m (k+1)+a*wave a (weight a (drop p)) m (k+1)-
        wave a (weight a (drop p)) m k := by
  have h := synthStep a (weight a p) m k
  rw [synth,trim,weightDrop,weightDrop] at h
  have := step a hp.dropUp k
  grind

/-- Formal chain rule in coefficient form with no convergence assumption. -/
theorem derivative (a : R) (hp : stop m p) (k : Nat) :
    wave a (weight a p) m k= -((k+1:Nat):R)*synth a p m (k+1) := by
  induction m generalizing p k with
  | zero => simp only [wave,synth,trim];grind
  | succ m ih =>
    induction k with
    | zero =>
      rw [weightStart a hp,synthStep,Semiring.natCast_one]
      have h := ih hp.dropUp 0
      rw [synth,trim,Semiring.natCast_one] at h
      grind
    | succ k g =>
      have h := ih hp.dropUp k
      have j := ih hp.dropUp (k+1)
      have d := weightStep a hp k
      rw [synth,trim] at h
      rw [synth,trim,Semiring.natCast_succ] at j
      rw [synthStep] at g
      rw [synthStep,Semiring.natCast_succ]
      grind

#print axioms derivative

end Optical.Lattice
