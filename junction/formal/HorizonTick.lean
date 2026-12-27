import HorizonFocus
import CondenseFinal
import Skyline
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
variable [Euclidean R] {f : Map R} {q : Model R}

variable {R₀ : Plane R}

/-- Truncation of either single spectrum controls the complete list.
    The two meshes never have to be combined. -/
theorem tick (hc : CompleteUnit R) (hk : 1≤K) (hr : 0<r) (hz : 0<Z)
    (ha : 200000≤A) (cut : 1024000*s=1)
    (p : Physical w₀ w₁ w₂ b c d e K F T T₁ T₂ φ φ₁ φ₂ U V P)
    (j : 2*(φ₁ r+φ₂ r)=3) (eq : Z^2=K*r) (l : Focus F n K Z r R₀)
    (roots : Roots (Stationary F) n r τ)
    (ht : 0<t) (h : 4*t≤Z) (seg : Backdrop.Pool μ ω s K U ∨ Backdrop.Pool μ ω s K V)
    (m : Trunc μ (10*t) N) : (n:R)*t≤A*(Z+t*(N:R)) := by
  let a := (2:R)⁻¹*t
  have a1 : 2*a=t := by
    unfold a; rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)]; grind
  have pa : 0<a := by grind
  have y := square pa
  have u : 32*a^2≤K*r := by
    rw [←eq]
    have := powWeak (show 0≤8*a by grind) (show 8*a≤Z by grind) 2
    grind
  obtain ⟨p₀,s₀,v₀,w₀,b₁,b₂,b₃,b₄,pp,sp,vp,wp,up,l₁,l₂⟩ := p.skyline hc hk hr j y u
  have e : (10*t)^2=400*a^2 := by rw [←a1]; grind
  have sm : ∀ i,i<N → μ i≤400*a^2 := by rw [←e]; exact m.low
  have lg : ∀ i,N≤i → 400*a^2<μ i := by rw [←e]; exact m.high
  have hs : 0≤s := by grind
  have hp : 0<K := by grind
  apply l.count hc hk hz eq ht h a1 ha roots up
  rcases seg with x|x
  · obtain ⟨_,_,w⟩ := Backdrop.pool hc hk cut p.other
    exact condense hc hs hp y x w sm lg b₁ b₂ b₃ b₄ pp sp vp wp l₁
  obtain ⟨_,_,w⟩ := Backdrop.pool hc hk cut p.behind
  exact condense hc hs hp y x w sm lg b₁ b₃ b₂ b₄ pp vp sp wp l₂

#print axioms tick

end Horizon
end Prism
