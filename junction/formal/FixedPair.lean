import FixedEstimate
import FixedArithmetic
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


/-- The common level can be any level between the zero-rate path
contribution and a quarter of the excess at the anchor. -/
theorem pairedCount (hc : CompleteUnit R) (hk : 1≤K)
    (p₀ : Physical w₀ w₁ w₂ b c d e K F T T₁ T₂ φ φ₁ φ₂ U V P)
    (hr : 0<r) (eq : 2*(φ₁ r+φ₂ r)=3) (hz : 0<Z) (ze : Z^2=K*r)
    (ub : Z^2≤384*K) (v : Focus F n K Z r G)
    (sp : 0<s) (sr : s≤r) (scale : 8*s*M*d*e=b*c) (cost : 0≤M*d*e)
    (roots : Roots (Stationary F) n r τ)
    (edge : ∀ i,i<n → s≤τ i) (level : ∀ i,i<n → F 0 (τ i)=L)
    (pos : L<F 0 s) (floor : I (I w₀) 1≤L)
    (pay : 4*(L-I (I w₀) 1)≤F 0 s-I (I w₀) 1) :
    b*c*(n:R)^4≤10^25*(M*d*e) := by
  have k : 0<K := by grind
  obtain ⟨a,ap,ae⟩ := positiveRoot hc (mul_pos k sp)
  have az : a≤Z := Count.ordered ap hz (by
    rw [ae,ze]; exact mul_le_mul_of_nonneg_left sr (le_of_lt k))
  obtain ⟨p,g,i,j,x,y,C⟩ := centerExists p₀ hc k sp ap ae
  let f : Map R := fun z => plane p g i j x y z+real ((P 0).v-L)
  obtain ⟨_,q⟩ := C.regular (n+3)
  have e0 := (p₀.fixedBasal hc).1
  apply fixedFourth k ap scale cost ae ub
  apply frequencyBudget (f:=f) hc k ap az ae ze v roots edge level sp pos
  · intro w h
    exact (q w h).primal.add (Germ.const _)
  · intro t ht
    unfold f
    rw [C.axis p₀ hc k ht]
    apply Bridge.ext <;> simp <;> grind
  intro z left right
  have big := (fixedScale z k ap hz ae ze left right rfl).1
  exact levelPrice (C.bound p₀ hc hk hr eq sp sr ap hz ae ze z left right) big
    (by rw [e0]; exact floor) (by rw [e0]; exact pay)

#print axioms pairedCount

end Horizon
end Prism
