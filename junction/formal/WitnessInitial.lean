import WitnessMultiplier
import WitnessFlux
import WitnessRescale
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

variable {P U S V : Table R}

structure ArmAt (P : Table R) (s : R) : Prop where
  mixture : Admittance s (jet P s)
  energy : s*(P 0 s)^2≤1

theorem ArmAt.bound (h : ArmAt P s) (q : 1024000*s=1) :
    Small (scaled s 1 P) 2 16384 := by
  have p : 0<s := by grind
  obtain ⟨_,_,v⟩ := h.mixture
  have w := v.spectral p
  obtain ⟨⟨a,b,c,_⟩,d⟩ := YLow.spectralBounds p w
  have t := w 1 0 (-(s^2)) (by
    intro z hz e
    have nn := mul_nonneg (le_of_lt p) hz
    have := Count.product nn nn e e
    grind)
  have x : P 0 s≤1024 := by
    apply sq_le (by grind)
    have y := mul_le_mul_of_nonneg_left h.energy (show (0:R)≤1024000 by grind)
    rw [←Semiring.mul_assoc,q,Semiring.one_mul] at y
    grind
  unfold jet at a b c d t
  dsimp only at a b c d t
  have r := mul_nonneg (le_of_lt p) (show 0 ≤ P 1 s by grind)
  have z := mul_nonneg (sq_nonneg (a:=s)) (show 0 ≤ P 2 s by grind)
  intro i l
  have k : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases k with rfl|rfl|rfl <;> unfold Abs scaled <;> grind

theorem smallProduct (h : ArmAt P s) (q : 1024000*s=1)
    (l : Stable (scaled s 1 U) N) (k : 2≤N) (b : 65536≤B) :
    Small (scaled s 1 (Moments.convolution U P)) 2 B := by
  have t := (l.cut k).forward (h.bound q)
  rw [scaledProduct,Semiring.one_mul] at t
  exact t.up (by grind)

variable [Euclidean R]

theorem smallSegment (hc : CompleteUnit R) (hs : 0<s)
    (p : CloseOne s (N+1) (scaled s 1 S)) :
    Abs (S 0 s) 2 ∧ Abs (4*s*S 1 s) 1 := by
  have v := p.stable hc hs
  have x := v.pos
  have y := v.value
  rw [scaledZero,Semiring.one_mul] at x y
  obtain ⟨B,l,w⟩ := p
  have b := w.small hc hs 1 (by omega)
  rw [offset] at b
  exact ⟨Abs.ofNonneg (le_of_lt x) y,(b.rewrite (by unfold scaled; grind) rfl).up (by grind)⟩

theorem opInit (h : Small (scaled s 1 V) 2 B)
    (l : Abs (S 0 s) 2 ∧ Abs (4*s*S 1 s) 1)
    (a : 6*B ≤ (4*s)^2 * Y) (hs : 0<s) :
    Abs (operator S V s) Y := by
  have v := (l.1.mul (h 2 (by omega))).add (l.2.mul (h 1 (by omega)))
  have w := v.scale (show (0:R)≤2 by grind)
  have q : Abs ((4*s)^2 * operator S V s) (6*B) :=
    w.rewrite (by unfold operator scaled; grind) (by grind)
  exact (q.up a).drop (square (by grind))

theorem scaledInit (h : Small (scaled s 1 V) 2 B)
    (p : 0<α) (l : α≤1) : Small (scaled s 1 (mult α V)) 2 B := by
  intro i hi
  exact ((h i hi).reduce (le_of_lt p) l).rewrite (by unfold mult scaled; grind) rfl

theorem multOp (S V : Table R) (s α : R) :
    operator S (mult α V) s=α*operator S V s := by
  unfold operator mult
  grind

#print axioms ArmAt.bound

end Witness
