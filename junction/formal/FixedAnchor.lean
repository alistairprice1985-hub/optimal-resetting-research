import FixedPrice
import FixedAltitude
import BridgeDetection
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F G : Plane R} {u τ : Nat → R} {m : Nat → R → R} {L : R}


variable [Euclidean R] {f : Map R}


/-- Bound the reciprocal-frequency budget using the excess mean itself. -/
theorem fixedPrice (hc : CompleteUnit R) (hk : 0<K)
    (ha : 0<a) (az : a≤Z) (hs : 0<s) (ae : a^2=K*s)
    (h : ∀ v, Slit v → Germ (n+3) f v)
    (eq : ∀ b, 0<b → f (real (K*b))=real (m 0 b-L)) (pos : L<m 0 s)
    (bound : ∀ z : C R,a≤4*z.re → mag z≤2*Z →
      mag (f (z*z)) ≤ (256*mag z*mag z*(a^2)⁻¹)^k*(m 0 s-L))
    (pay : ((8*(k*2):Nat):R)≤B)
    (band : Count.Band u n a Z) (l : Moments.Ladder m (n+1))
    (roots : Moments.Roots (Moments.Stationary m) n b τ)
    (sc : Count.Scaled τ u n K) (level : ∀ i, i<n → m 0 (τ i)=L) :
    Count.Blaschke u n Z a B := by
  let r := Z-a*(4:R)⁻¹
  have d : Count.Disk Z a a 0 r := by
    refine ⟨ha,az,?_,by have := square ha; grind⟩
    unfold r
    have := Field.mul_inv_cancel (show (4:R)≠0 by grind)
    grind
  let G : Map R := fun z => f (z*z)
  obtain ⟨i,ct⟩ := levelLink hc hk h eq d band l roots sc level
  have value : sq G a 0=(m 0 s-L)^2 := by
    change sqn (f (real a*real a))=_
    rw [show real a*real a=real (K*s) by apply ext <;> simp <;> grind,eq _ hs,sqnReal]
  apply RealScale.bound hc band
  refine ⟨a,0,r,2^(8*(k*2))*((a^2)⁻¹)^(k*2)*(m 0 s-L)^2,k*2,8*(k*2),
    sq G,d,i,⟨?_,ct⟩,?_,?_,pay⟩
  · intro x y edge
    obtain ⟨_,v,t⟩ := diskRegion d (show rad Z x y ≤ r^2 by rw [edge]; exact le_refl _)
    exact fixedEdge (bound ⟨x,y⟩ v t)
  · rw [value]
    exact square (by grind)
  rw [value]
  exact fixedAnchor ha k _

#print axioms fixedPrice

end Bridge
