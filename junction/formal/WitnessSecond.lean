import WitnessFlux
import WitnessFirst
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
variable {S V U P J G : Table R} {H0 : R}

theorem probeContradiction (h : Probe P N s X) (hs : 0<s)
    (a : 0<α) (v : 1≤2*α*(1+H0)) (l : 0≤H0)
    (b : Abs (scaled s α P N) (512*B))
    (z : 2048*s*X*B*(1+H0)<2^N) : False := by
  have e : α*2^N ≤ 1024*s*X*B := by
    have k := mul_le_mul_of_nonneg_left (h.growth hs) (le_of_lt a)
    have p := mul_le_mul_of_nonneg_left b.2 (mul_nonneg (le_of_lt hs) (le_of_lt h.positive))
    unfold scaled at k p
    grind
  have u := mul_le_mul_of_nonneg_right v (High.pow_nn (show (0:R)≤2 by grind) N)
  have t := mul_le_mul_of_nonneg_right e (show 0≤1+H0 by grind)
  grind

variable [Euclidean R] {f : Map R}

/-- G=J₀/B*, J=J/B*, α=c/B*, V=α U p₂, P=p₂.
    H₀ controls the raw local contribution of U p₂ at s.
    B covers the wide-disk norm of the background and initial data. -/
structure Second (S V U P J G : Table R) (s B X H₀ α : R) (N : Nat) : Prop where
  equation : Equation S V J G s B N
  segment : CloseOne s (N+1) (scaled s 1 S)
  multiplier : CloseOne s N (scaled s 1 U)
  wide : Wide s N (scaled s 1 G) B
  admittance : Ladder P N
  factor : Ladder U N
  split : ∀ x, 0<x → V 0 x=U 0 x*(α*P 0 x)
  scale : 0<α ∧ 1≤B ∧ 0≤H₀
  baseline : G 0 s+α=1
  localSize : Abs (operator S V s) (α*H₀)
  probe : Probe P N s X
  order : 2048*s*X*B*(1+H₀)<2^N

theorem Second.loud (h : Second S V U P J G s B X H0 α N)
    (hc : CompleteUnit R) (p : 2*E≤1) :
    ¬Quiet (scaled s 1 J) N E := by
  intro u
  have e := h.equation
  obtain ⟨a,b,l⟩ := h.scale
  have v : 1≤2*α*(1+H0) := by
    have y := h.localSize.1
    have t := h.baseline
    have r := e.law s e.sPos
    have w := (u.small 0 (by omega)).2
    rw [scaledZero,Semiring.one_mul] at w
    grind
  have bnd := e.recover (h.segment.stable hc e.sPos) (u.small.up (by grind))
    (h.wide.small hc e.sPos) (h.multiplier.stable hc e.sPos)
    h.factor h.admittance h.split
  exact probeContradiction h.probe e.sPos a v l (bnd N (by omega)) h.order

theorem Second.anchor (h : Second S V U P J G s B X H0 α N)
    (hc : CompleteUnit R) (pe : 0<E) (p : 2*E≤1) (e : L^2 ≤ 2^k*E^2)
    (l : Coefficients f s N (scaled s 1 J)) (a : ∀ z, Slit z → Germ (n+3) f z) :
    Anchor f s L (k+12*N) :=
  l.anchor hc h.equation.sPos a pe e (h.loud hc p)

#print axioms Second.anchor

end Witness
