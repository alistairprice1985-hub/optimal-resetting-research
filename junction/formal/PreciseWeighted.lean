import PreciseHigh
import PreciseWitness
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

open Count
variable [Euclidean R]

theorem paidBand (hc:CompleteUnit R) (hk:0<K) (pa:0<a) (ha:1≤A^2*a)
    (hz:0<Z) (hd:1≤D) (hA:1≤A^2) (hu:0<t) (endp:K*b≤Z^2)
    (der:Ladder F (n+1)) (large:LargeRates F n b K a Z (A^2) D)
    (l:k≤n) (r:Roots (Stationary F) k b τ)
    (above:∀i,i<k → a^2≤K*τ i) (below:∀i,i<k → K*τ i≤t^2) :
    (k:R)≤121*A^4*D*t := by
  obtain ⟨x,s,h⟩:=scaledList hc hk r
  have q:Count.Band x k a Z:=by
    intro i j
    refine ⟨Count.ordered pa (h _ j) (by rw [s i j];exact above _ j),
      Count.ordered (h _ j) hz ?_⟩
    rw [s i j]
    exact le_trans (mul_le_mul_of_nonneg_left (r.range i j).2 (le_of_lt hk)) endp
  have z (i) (w:i<k):x i≤t:=Count.ordered (h _ w) hu (by rw [s i w];exact below _ w)
  obtain ⟨_,bl⟩:=large k l τ x r s q
  apply pay ha hu _ z
  have w:=Count.one hA hd
  rcases bl with v|⟨S,p,y⟩
  · obtain ⟨f,g,h⟩ := Count.low q w v
    exact ⟨f,by grind,h⟩
  cases k with
  | zero =>
    refine ⟨fun _=>0,?_,by intro i hi;omega⟩
    rw [partialSum];grind
  | succ k => exact shiftedPay hc p (fun i hi=>der i (by omega)) r hk s pa w q y

theorem smallRank (hc:CompleteUnit R) (hk:1≤K) (kk:K≤2^p)
    (cutoff:a^2≤K*t) (der:Ladder F (n+1))
    (sd:SmallRates F H n t K c L) (w:m≤n)
    (r:Roots (Stationary F) m b τ) (s:∀i,i<m → K*τ i<a^2) :
    m≤2*p+24:=by
  have e : Roots (Stationary F) m t τ := by
    refine ⟨?_,r.mono,r.vanish⟩
    intro i hi
    refine ⟨(r.range i hi).1,?_⟩
    apply (mul_le_mul_iff_of_pos_left (show 0<K by grind)).mp
    have := s i hi
    grind
  have d : Ladder H (m+1) := fun j hj => sd.deriv j (by omega)
  exact lowCount hc hk kk sd.len sd.truncation d (fun j hj=>der j (by omega))
    (fun j hj=>sd.sign j (by omega)) sd.renewal sd.hit sd.path (sd.survival m w) e
#print axioms paidBand
#print axioms smallRank

end Prism.Precision
