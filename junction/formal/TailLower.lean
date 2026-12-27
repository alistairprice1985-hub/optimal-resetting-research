import TailPayment
import TailTrace
import TailAnchor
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


variable {f₁ f₂ : Map R} {u₀ ξ : C R} {m : Nat → R → R}
variable {Q W q h α θ : R}

theorem lowerWeight (hc : CompleteUnit R) (hk : 0<K)
    (ap : 0<a) (l : 2*a≤w) (wz : w≤Z) (ae : 4*a^2=K*s) (we : w^2=K*t)
    (sp : 0<s)
    (lad : Moments.Ladder m (n+1))
    (an : ∀ z, Slit z → Analytic (n+3) f f₁ z)
    (axis : ∀ v,0<v → f (real (K*v))=real (m 0 v-Q))
    (low : 0≤L) (pos : 0<m 0 s-Q)
    (price : L^2≤2^(12*k)*(m 0 s-Q)^2)
    (large : s*(m 0 s-Q)≤2*t^2*m 1 t)
    (bound : ∀ z : C R,a≤4*z.re → mag z≤2*Z →
      mag (f (z*z)) ≤ (256*mag z*mag z*(a^2)⁻¹)^k*L)
    (band : Count.Band u n w Z)
    (roots : Roots (Stationary m) n r τ)
    (sc : Count.Scaled τ u n K) :
    ∃ j:Nat,(j:R)*a≤2*w ∧ Count.Blaschke u n Z w (tailBits k j:R) := by
  let d := Z-w*(4:R)⁻¹
  let δ := a*(4:R)⁻¹
  have wp : 0<w := by grind
  have δe : 4*δ=a := by
    have := Field.mul_inv_cancel (show (4:R)≠0 by grind)
    unfold δ;grind
  have disk : Count.Disk Z w w 0 d := by
    refine ⟨wp,wz,?_,by have := square wp;grind⟩
    have := Field.mul_inv_cancel (show (4:R)≠0 by grind)
    unfold d;grind
  have ax := tailAxis hk an lad axis
  have dg := tailCauchy hc ap l δe disk an low bound
  have links := tailTrace hk (show 0<δ by grind) disk an ax
  have inside := links.interior hc hk lad roots sc (fun i h=>lt_of_lt_of_le wp (band i h).1)
    (Nat.le_refl _)
  obtain ⟨p,pw⟩ := tailUnit hk ap ae we δe sp pos large (tailAxisValue (δ:=δ) hk ax wp we)
  have hp : L^2≤2^(12*k+6)*((a^2)⁻¹*w^2)^4*sq (scaledTail δ f₁) w 0 := by
    have s := mul_le_mul_of_nonneg_left p
      (le_of_lt (power_pos (show (0:R)<2 by grind) (12*k)))
    rw [Semiring.pow_add]
    exact le_trans (le_trans price s) (by grind)
  obtain ⟨j,q,x⟩ := exponentStep hc ap (show a≤w by grind)
  refine ⟨j,q,RealScale.bound hc band ?_⟩
  refine ⟨w,0,d,_,k*2,tailBits k j,_,disk,inside,dg,pw,?_,le_refl _⟩
  rw [show rad 0 w 0=w^2 by unfold rad;grind]
  exact payTail (le_of_lt (inv_pos_iff.mpr (square ap))) (sq_nonneg (a:=w)) (le_of_lt pw) x hp

#print axioms lowerWeight

end Horizon
end Prism
