import WitnessJets
import WitnessLarge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable {m : Table R} {T : Nat → Map R} {f : Map R}

theorem matchLine (hc : CompleteUnit R) (hs : 0<s) (d : Moments.Ladder m (N+1))
    (v : ∀ x, 0<x → (T 0 (real x)).re=m 0 x)
    (e : ∀ i, i<N → StepAt (T i) (T (i+1)) (real s))
    (g : ∀ i, i≤N → Germ 3 (T i) (real s)) :
    ∀ i, i≤N → line T i s 0=m i s := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have z : ∀ j, j<i → line T (0+j) s 0=m j s := by
      intro j hj
      rw [Nat.zero_add]
      exact ih j hj (by omega)
    have t := linePoly e (j:=0) (n:=i) (a:=fun j => m j s) (by omega) z
    have q := (lineCont (g i hi)).sub (Cont.const (m i s))
    have u : line T i s 0-m i s=0 := by
      apply flatCoeff q (polyApprox hc hs d hi)
      apply (t.and (Cont.real.lower hs)).imp
      intro x y l
      have a : line T 0 x 0=m 0 x := by
        unfold line
        rw [Semiring.pow_zero,Semiring.one_mul]
        exact v _ l.2
      have b := l.1
      rw [a,Nat.zero_add] at b
      exact b
    grind

theorem realCoefficients (hc : CompleteUnit R) (hs : 0<s)
    (d : Moments.Ladder m (N+1)) (v : ∀ x, 0<x → (f (real x)).re=m 0 x)
    (c : Germ (N+3) f (real s)) :
    Coefficients f s N (scaled s 1 m) := by
  obtain ⟨T,rfl,e,w⟩ := c.tails
  have a : ∀ i, i≤N → Germ 3 (T i) (real s) := by
    intro i hi
    exact ⟨_,e i (by omega),_,e (i+1) (by omega),_,e (i+2) (by omega),w (i+3) (by omega)⟩
  have l : ∀ i, i<N → StepAt (T i) (T (i+1)) (real s) := fun i hi => e i (by omega)
  refine ⟨T,rfl,l,a,?_⟩
  intro i hi
  have p := matchLine hc hs d v l a i hi
  unfold scaled
  rw [←p,show (-4*s)=4*s*(-1) by grind,Moments.pow_mul_base (4*s) (-1) i]
  unfold line real
  grind

def diffOne (m : Table R) : Table R
  | 0 => fun x => m 0 x-1
  | j+1 => m (j+1)

theorem diffOneLadder (d : Moments.Ladder m n) : Moments.Ladder (diffOne m) n := by
  intro i hi
  cases i with
  | zero =>
    apply ((d 0 hi).sub (Moments.Der.const 1)).eq
    intro x
    rw [diffOne]
    grind
  | succ i => exact d (i+1) hi

theorem diffOneOffset (s : R) (m : Table R) :
    scaled s 1 (diffOne m) = offset (scaled s 1 m) := by
  funext i
  cases i with
  | zero => rw [offset,scaledZero,scaledZero,diffOne]; grind
  | succ i => rfl

#print axioms realCoefficients

end Witness
