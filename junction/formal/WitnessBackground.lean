import WitnessDirect
import WitnessMultiplier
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

variable [Euclidean R] {m S U P : Table R} {f : Map R}

def segment (K : R) (S : Table R) := resize K⁻¹ 1 S
def signal (K β : R) (S m : Table R) := mult β (op (segment K S) (normalized K m))
def side (α : R) (U P : Table R) := mult α (Moments.convolution U P)
def rest (K α β : R) (S m U P : Table R) : Table R :=
  fun i x => signal K β S m i x-op (segment K S) (side α U P) i x

theorem segmentLadder (hk : 1≤K) (d : Moments.Ladder S N) :
    Moments.Ladder (segment K S) N :=
  resizeLadder (inverseScale hk).1 (inverseScale hk).2 _ d

theorem signalLadder (hk : 1≤K) (β : R) (d : Moments.Ladder S (N+1))
    (v : Moments.Ladder m (N+2)) : Moments.Ladder (signal K β S m) N :=
  multLadder β (opLadder (segmentLadder hk d) (normalizeLadder hk v))

theorem sideLadder (α : R) (d : Moments.Ladder U N) (v : Moments.Ladder P N) :
    Moments.Ladder (side α U P) N := multLadder α (multiply d v)

theorem sideZero (α : R) (U P : Table R) (x : R) :
    side α U P 0 x=U 0 x*(α*P 0 x) := by
  unfold side mult
  rw [convZero]
  grind

theorem restLadder (hk : 1≤K) (α β : R)
    (d : Moments.Ladder S (N+1)) (v : Moments.Ladder m (N+2))
    (u : Moments.Ladder U (N+2)) (p : Moments.Ladder P (N+2)) :
    Moments.Ladder (rest K α β S m U P) N :=
  diffLadder (signalLadder hk β d v)
    (opLadder (segmentLadder hk d) (sideLadder α u p))

theorem restLaw (K α β : R) (S m U P : Table R) (x : R) :
    signal K β S m 0 x-rest K α β S m U P 0 x =
      operator (segment K S) (side α U P) x := by
  unfold rest
  rw [opValue]
  grind

theorem secondAxis (hk : 0<K) (p : 0<β)
    (e : ∀ x, 0<x → f (real x)=real (signal K β S m 0 x)) :
    ∀ x, 0<x → real (K^3*β⁻¹)*f (real (K*x))=real (operator S m x) := by
  intro x px
  rw [e _ (mul_pos hk px)]
  unfold signal mult segment normalized
  apply Bridge.ext
  · simp only [mulRe,realRe,realIm]
    have := Field.inv_mul_cancel (show β≠0 by grind)
    rw [←scaleOp hk S m x]
    grind
  simp
  grind


structure WideBound (G : Table R) (s B : R) (N : Nat) : Prop where
  data : ∃ f, Shape f s N ∧ (∀ x, 0<x → (f (real x)).re=G 0 x) ∧
    ∀ z, mag z ≤ 13*s → mag (f z) ≤ B

theorem WideBound.wide (h : WideBound m s B N) (hc : CompleteUnit R) (hs : 0<s)
    (v : Moments.Ladder m (N+1)) : Wide s N (scaled s 1 m) B := by
  obtain ⟨f,q,e,w⟩ := h.data
  exact q.wide hc hs v e w

#print axioms secondAxis

end Witness
