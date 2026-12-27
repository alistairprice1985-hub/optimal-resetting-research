import HorizonFocus
import FixedAnchor
import HorizonChoice
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable {L E : R} {w₀ w₁ w₂ : R → R}
variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}


variable [Euclidean R] {G : Plane R} {f : Map R} {u : Nat → R}


/-- Squared frequencies lie in a common band. -/
theorem place (hc : CompleteUnit R) (kp : 0<K)
    (az : a≤Z) (ap : 0<a) (ae : a^2=K*s) (eq : Z^2=K*r)
    (roots : Roots (Stationary F) n r τ)
    (edge : ∀ i, i<n → s≤τ i) :
    ∃ u, Count.Band u n a Z ∧ Count.Scaled τ u n K := by
  have e : ∀ i : Nat, ∃ z, i<n → a≤z ∧ z≤Z ∧ z^2=K*τ i := by
    intro i
    by_cases h : i<n
    · have j := mul_le_mul_of_nonneg_left (edge i h) (le_of_lt kp)
      have v := mul_le_mul_of_nonneg_left (roots.range i h).2 (le_of_lt kp)
      obtain ⟨x,a,b,c⟩ := Count.root_interval hc ap az (by rw [ae]; exact j) (by rw [eq]; exact v)
      exact ⟨x,fun _ => ⟨a,b,c⟩⟩
    exact ⟨0,fun l => False.elim (h l)⟩
  exact ⟨fun i => Classical.choose (e i),fun i hi =>
    ⟨(Classical.choose_spec (e i) hi).1,(Classical.choose_spec (e i) hi).2.1⟩,
    fun i hi => (Classical.choose_spec (e i) hi).2.2⟩

theorem weightedPair (hc : CompleteUnit R) (hk : 0<K)
    (ap : 0<a) (az : a≤Z) (v : Focus F n K Z r G)
    (roots : Roots (Stationary F) n r τ)
    (band : Count.Band u n a Z) (sc : Count.Scaled τ u n K)
    (bl : Count.Blaschke u n Z a 2000) :
    a*(n:R)^2≤144000000*Z := by
  have h : HighWitness u n Z 200 := by
    have i := v.path.series.interior hc hk (v.ladder _) roots sc
      (fun i e => lt_of_lt_of_le ap (band i e).1) (Nat.le_refl _)
    exact ⟨G,_,200,v.tan,i,expCost R,by rw [show ((200:Nat):R)=200 from Semiring.natCast_eq_ofNat 200]; exact le_refl _⟩
  have je := h.bound hc (by grind) band ap
  have top := Count.high ap az band (by grind) je
  obtain ⟨y,hy,e⟩ := Count.low band (by grind) bl
  have count := Count.weights (le_of_lt ap) (by grind)
    (fun i hi => ⟨lt_of_lt_of_le ap (band i hi).1,(e i hi).2⟩) top hy
  exact le_trans count (by grind)

#print axioms weightedPair

end Horizon
end Prism
