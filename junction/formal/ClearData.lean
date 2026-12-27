import ClearSeries
import ClearTransfer
import VariationBase
import ArborCertified
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}
variable {M : Arbor.Matrix R}

variable {K : R}
abbrev UniformMedium (b c x y K : R) :=
  Arbor.Medium (fun _ => 1) (fun _ => 1) (fun _ => 1) b c x y K


/-- The two real functions are equal on all strictly positive rates.
    The rate zero is treated separately by the physical model. -/
theorem physical (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (g : UniformMedium b c x y K) (hz : 0<z) :
    top E z (x+y) (x-y) (2*b-1)=
      (1+z^2*g.meanTable hc 0 (z^2))*bot E z (x+y) (x-y) := by
  obtain ⟨i,j,k,l,r⟩ := g.lengths
  obtain ⟨u,v,w⟩ := g.floor
  have h := Arbor.graph u i j k v w l r
  have a := Reflect.sq hz
  obtain ⟨_,_,_,_,p⟩ := h.four hc a
  exact ratio hc e hz k p (p.value hc ((g.solved hc).1.expected _ a))

theorem identityMain (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (g : UniformMedium b c x y K) (hz : 0<z) :
    plus E (x+y) (x-y) (2*b-1) z-minus E (x+y) (x-y) (2*b-1) z =
      z^2*g.meanTable hc 0 (z^2)*base E (x+y) (x-y) z := by
  have w := physical hc e g hz
  unfold top bot at w
  unfold plus minus base
  grind

def Pattern (a d p : R) :=
  ∀ i : Nat, 1≤i → value a d p i≤value a d p (i+1) →
    value a d p (i+1)<value a d p (i+2)

def Fits (f : R → R) :=
  ∃ u v w q A H B, Variation.Data u v w q A H B f

theorem fitExact (hc : CompleteUnit R) (g : UniformMedium b c x y K) (h : 0<x+y)
    (p : Pattern (x+y) (x-y) (2*b-1)) :
    ∃ A H B, Variation.Data
      (shift (left (x+y) (x-y) (2*b-1))) (shift (right (x+y) (x-y) (2*b-1)))
      (bottom (x+y) (x-y)) (value (x+y) (x-y) (2*b-1)) A H B (g.meanTable hc 0) := by
  obtain ⟨E,e⟩ := Switch.BM.existsExp hc
  obtain ⟨l,r,u⟩ := expansions hc e (x+y) (x-y) (2*b-1)
  obtain ⟨A,s,q⟩ := l.shifted hc
  obtain ⟨H,t,w⟩ := r.shifted hc
  obtain ⟨B,v⟩ := u.entire.represent hc
  refine ⟨A,H,B,l.entire.offset,r.entire.offset,u.entire,positive h (x-y),s,t,v,
    identity h (x-y) (2*b-1),?_,p⟩
  intro a ha
  obtain ⟨z,hz,j⟩ := DiskProof.positiveRoot hc ha
  have k := identityMain hc e g hz
  rw [q _ hz,w _ hz,equal0,←u.eq v hz,j] at k
  exact le_antisymm ((mul_le_mul_iff_of_pos_left ha).mp (by grind))
    ((mul_le_mul_iff_of_pos_left ha).mp (by grind))

theorem fit (hc : CompleteUnit R) (g : UniformMedium b c x y K) (h : 0<x+y)
    (p : Pattern (x+y) (x-y) (2*b-1)) : Fits (g.meanTable hc 0) := by
  obtain ⟨A,H,B,v⟩ := fitExact hc g h p
  exact ⟨_,_,_,_,A,H,B,v⟩
#print axioms fit
end Clear

