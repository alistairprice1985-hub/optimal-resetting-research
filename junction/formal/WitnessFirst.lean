import WitnessProbe
import WitnessQuiet
import WitnessDen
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

open Moments
variable {m g : Table R} {f : Map R}

def speed (m : Table R) (s : R) := scaled s (-1) (Count.velocity m)

theorem speedBound (u : Quiet (speed m s) N B) :
    ∃ t, 0<t ∧ 2*t=1 ∧ ∀ i, i<N →
      Abs (scaled s s m (i+1)) (4*s^2*B*t^i) := by
  obtain ⟨t,p,e,h⟩ := u
  refine ⟨t,p,e,?_⟩
  intro i hi
  have k := (h i (by omega)).neg.scale (show 0≤4*s^2 by have := sq_nonneg (a:=s); grind)
  have l : 4*s^2*(-speed m s i)=((i+1:Nat):R)*scaled s s m (i+1) := by
    rw [←velocity]
    unfold speed scaled
    grind
  rw [l] at k
  exact (k.relax (castOne i)).rewrite rfl (by grind)

structure First (m g : Table R) (s B X : R) (N : Nat) : Prop where
  deriv : Ladder m N
  survival : Ladder g N
  renewal : Renewal m g
  positive : 0 ≤ s*m 0 s
  cap : 8*(s*m 0 s) ≤ 1
  cost : 128*(4*s^2*B)≤1
  probe : Probe g N s X
  order : 8*X<2^N

theorem First.loud (h : First m g s B X N) (hs : 0<s) (pb : 0<B) :
    ¬Quiet (speed m s) N B := by
  intro u
  obtain ⟨t,p,e,w⟩ := speedBound u
  have nn := mul_nonneg (show 0≤4*s^2 by have := square hs; grind) (le_of_lt pb)
  have v := h.cap
  have k := h.positive
  have l := denStable (m:=m) nn h.cost (by rw [scaledZero]; exact k)
    (by rw [scaledZero]; exact v) p e w
  have b : Small (scaled s s m) N 1 := by
    intro i hi
    cases i with
    | zero =>
      rw [scaledZero]
      exact Abs.ofNonneg k (by grind)
    | succ i =>
      have z := pow_le p (show t≤1 by grind) i
      rw [Semiring.one_pow] at z
      have := mul_le_mul_of_nonneg_left z nn
      have := h.cost
      exact (w i hi).up (by grind)
  have q : Small (conv (scaled s 1 (den m)) (scaled s s g)) N 1 := by
    intro i hi
    rw [denEq h.deriv h.survival h.renewal hs i hi]
    exact b i hi
  have a := (l.solve q N (by omega)).2
  have y := h.probe.positive
  have := mul_le_mul_of_nonneg_left a (show 0≤2*X by grind)
  have := h.probe.growth hs
  have := h.order
  grind

variable [Euclidean R]

theorem First.anchor (h : First m g s B X N) (hc : CompleteUnit R)
    (hs : 0<s) (pb : 0<B) (e : L^2≤2^k*B^2)
    (l : Coefficients f s N (speed m s)) (a : ∀ z, Slit z → Germ (n+3) f z) :
    Anchor f s L (k+12*N) :=
  l.anchor hc hs a pb e (h.loud hs pb)

#print axioms First.anchor

end Witness
