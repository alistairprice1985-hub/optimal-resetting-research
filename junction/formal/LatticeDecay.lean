import Lattice
import SwitchBMAdd
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

variable {P Q M M' : C R}

variable {E : R → R}
open Switch.BM

theorem decayStep (e : Exponential E) (s t : R) :
    E (-(s+t))*t ≤ E (-s)-E (-(s+t)) ∧ E (-s)-E (-(s+t)) ≤ E (-s)*t := by
  have i := mul_le_mul_of_nonneg_left (e.lower t) (le_of_lt (e.pos (-(s+t))))
  have j := mul_le_mul_of_nonneg_left (e.lower (-t)) (le_of_lt (e.pos (-s)))
  rw [←e.add,show -(s+t)+t= -s by grind] at i
  rw [←e.add,show -s+ -t= -(s+t) by grind] at j
  grind

theorem decayOne (e : Exponential E) (o : 0≤s) :
    E (-s)≤1 ∧ 1-E (-s)≤s ∧ s-(1-E (-s))≤s^2 := by
  have i := decayStep e 0 s
  rw [show (0:R)+s=s by grind,show -(0:R)=0 by grind,e.zero] at i
  have := mul_nonneg (le_of_lt (e.pos (-s))) o
  have := mul_le_mul_of_nonneg_right i.2 o
  grind

theorem decayStrict (e : Exponential E) (o : 0<s) : E (-s)<1 := by
  have i := decayStep e 0 s
  rw [show (0:R)+s=s by grind,show -(0:R)=0 by grind,e.zero] at i
  have := mul_pos (e.pos (-s)) o
  grind

theorem decayPair (e : Exponential E) (o : 0≤s) (l : 1≤x) :
    0≤E (-s)-E (-s*x) ∧ E (-s)-E (-s*x)≤s*(x-1) ∧
    s*(x-1)-(E (-s)-E (-s*x))≤s^2*x*(x-1) := by
  have u := mul_nonneg o (show 0≤x-1 by grind)
  have i := decayStep e s (s*(x-1))
  rw [show -(s+s*(x-1))= -s*x by grind] at i
  have := mul_nonneg (le_of_lt (e.pos (-s*x))) u
  have := mul_le_mul_of_nonneg_right (decayOne e o).1 u
  have := mul_le_mul_of_nonneg_right (e.lower (-s*x)) u
  grind

#print axioms decayPair
end Optical.Lattice
