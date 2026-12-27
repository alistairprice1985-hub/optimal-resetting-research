import HorizonMain
import FixedCompact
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


/-- Either length times its own mass can pay for the stationary count.
This holds for any larger positive real allowance A. -/
theorem massUpper (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (ap : 0<A)
    (l : (0<d ∧ d≤1 ∧ d*I w₁ d≤A) ∨ (0<e ∧ e≤1 ∧ e*I w₂ e≤A))
    (roots : Roots (Stationary (g.meanTable hc)) n t τ) :
    (n:R)^4≤4000000*200000^4*(1+A) := by
  obtain ⟨metric⟩ := Bridge.metric hc
  letI : Euclidean R := metric
  obtain ⟨_,_,_,_,_,_,_,_,_,model⟩ := build hc (g.solved hc)
  have hk := g.bound
  have kp : 0<K := by grind
  obtain ⟨D,dp,o⟩ := positiveRoot hc (mul_pos (inv_pos_iff.mpr kp) ap)
  have u : K*D^2=A := by
    rw [o,←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  obtain ⟨r,Z,s,G,p,w,j,eq,hz,ub,cut,v,list⟩ := choose hc hk model roots
  have z : 0<Z := by grind
  rw [←u]
  apply balance hc z (le_of_lt dp) ub (by grind)
  intro x h w
  rcases l with ⟨i,r,q⟩|⟨i,r,q⟩
  · obtain ⟨μ,ω,N,a,y,q⟩ := massCompact hc hk cut model.behind i r h dp (by grind)
    exact ⟨N,tick hc hk p z (le_refl _) cut model j eq v list h w (Or.inl a) y,q⟩
  obtain ⟨μ,ω,N,a,y,q⟩ := massCompact hc hk cut model.other i r h dp (by grind)
  exact ⟨N,tick hc hk p z (le_refl _) cut model j eq v list h w (Or.inr a) y,q⟩

#print axioms massUpper
end Horizon
end Prism
