import FixedWeight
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


/-- Eliminate the two auxiliary frequencies from the weighted count. -/
theorem fixedFourth (kp : 0<K) (ap : 0<a)
    (scale : 8*s*M*d*e=b*c) (cost : 0≤M*d*e)
    (low : a^2=K*s) (hi : Z^2≤384*K) (pair : a*(n:R)^2≤144000000*Z) :
    b*c*(n:R)^4≤10^25*(M*d*e) := by
  have v := powWeak (mul_nonneg (le_of_lt ap) (sq_nonneg (a:=(n:R)))) pair 2
  have cap : s*(n:R)^4≤10^23 := by
    apply (mul_le_mul_iff_of_pos_left kp).mp
    have l := congrArg (fun t => t*(n:R)^4) low
    dsimp only at l
    grind
  have y := mul_le_mul_of_nonneg_right cap cost
  rw [←scale]
  grind

theorem frequencyBudget (hc : CompleteUnit R) (hk : 0<K)
    (ap : 0<a) (az : a≤Z) (ae : a^2=K*s) (eq : Z^2=K*r)
    (v : Focus F n K Z r G) (roots : Roots (Stationary F) n r τ)
    (edge : ∀ i,i<n → s≤τ i) (level : ∀ i,i<n → F 0 (τ i)=L)
    (sp : 0<s) (pos : L<F 0 s)
    (h : ∀ w, Slit w → Germ (n+3) f w)
    (axis : ∀ b, 0<b → f (real (K*b))=real (F 0 b-L))
    (bound : ∀ z : C R,a≤4*z.re → mag z≤2*Z →
      mag (f (z*z)) ≤ (256*mag z*mag z*(a^2)⁻¹)^106*(F 0 s-L)) :
    a*(n:R)^2≤144000000*Z := by
  obtain ⟨u,l,j⟩ := place hc hk az ap ae eq roots edge
  have pr : ((8*(106*2):Nat):R)≤2000 := by
    change ((1696:Nat):R)≤2000
    rw [show ((1696:Nat):R)=1696 from Semiring.natCast_eq_ofNat 1696]
    grind
  exact weightedPair hc hk ap az v roots l j
    (fixedPrice hc hk ap az sp ae h axis pos bound pr l (v.ladder _) roots j level)

#print axioms frequencyBudget
#print axioms fixedFourth

end Horizon
end Prism
