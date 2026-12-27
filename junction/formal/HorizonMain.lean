import HorizonChoice
import HorizonTick
import HorizonBalance
import HorizonCompact
import PrismSlow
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

/-- No restriction on the length, density variations or spectral
    gap of the unselected side, apart from the common contrast. -/
theorem oneSide (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (l : Allowed d K k ∨ Allowed e K k)
    (roots : Roots (Stationary (g.meanTable hc)) n t τ) :
    (n:R)^4≤1000000000000000*200000^12*K*(1+(k:R))^2 := by
  obtain ⟨metric⟩ := Bridge.metric hc
  letI : Euclidean R := metric
  obtain ⟨_,_,_,_,_,_,_,_,_,model⟩ := build hc (g.solved hc)
  have hk := g.bound
  obtain ⟨r,Z,s,G,p,w,j,eq,hz,ub,cut,v,list⟩ := choose hc hk model roots
  have q : 1≤1+(k:R) := by have := cast_nn (R:=R) k; grind
  have endp : K*r≤Z^2 := by rw [eq]; exact le_refl _
  by_cases mode : (Allowed d K k ∧ Mode d (K⁻¹*s) w₁) ∨ (Allowed e K k ∧ Mode e (K⁻¹*s) w₂)
  · have u := model.slow hc hk p w j eq hz (le_refl _) (le_refl _) cut mode n
    exact u.bound hc hk (by grind) q endp (v.ladder _) list v.path v.tan ub
  refine Count.upper hc hk hz ub endp (by grind) q (v.ladder _) list (Or.inl ?_)
  intro x h u
  have a : (12800:R)≤200000 := by grind
  have z : 0<Z := by grind
  rcases l with i|i
  · obtain ⟨μ,ω,e₀,f₀⟩ := select hc hk cut model.behind i
      (fun h => mode (Or.inl ⟨i,h⟩))
    obtain ⟨N,y,g⟩ := partition f₀ hc a (le_refl _) h
    exact ⟨N,tick hc hk p z (le_refl _) cut model j eq v list h u (Or.inl e₀) y,g⟩
  obtain ⟨μ,ω,e₀,f₀⟩ := select hc hk cut model.other i
    (fun h => mode (Or.inr ⟨i,h⟩))
  obtain ⟨N,y,g⟩ := partition f₀ hc a (le_refl _) h
  exact ⟨N,tick hc hk p z (le_refl _) cut model j eq v list h u (Or.inr e₀) y,g⟩

/-- At small reflecting lengths, effective contrast is K times
    the square of just one length. The endpoint L=0 is included. -/
theorem short (hc : CompleteUnit R) (g : Medium w₀ w₁ w₂ b c d e K)
    (l : d≤L ∨ e≤L) (u : L≤1)
    (roots : Roots (Stationary (g.meanTable hc)) n t τ) :
    (n:R)^4≤4000000*200000^4*(1+K*L^2) := by
  obtain ⟨metric⟩ := Bridge.metric hc
  letI : Euclidean R := metric
  obtain ⟨_,_,_,_,_,_,_,_,_,model⟩ := build hc (g.solved hc)
  have hk := g.bound
  obtain ⟨r,Z,s,G,p,w,j,eq,hz,ub,cut,v,list⟩ := choose hc hk model roots
  have hl : 0≤L := by have := g.lengths; grind
  have z : 0<Z := by grind
  apply balance hc z hl ub (by grind)
  intro x h w
  rcases l with i|i
  · obtain ⟨μ,ω,N,a,y,q⟩ := compact hc hk cut model.behind (le_trans i u) h
    have := mul_le_mul_of_nonneg_left i (show 0≤10*x by grind)
    exact ⟨N,tick hc hk p z (le_refl _) cut model j eq v list h w (Or.inl a) y,by grind⟩
  obtain ⟨μ,ω,N,a,y,q⟩ := compact hc hk cut model.other (le_trans i u) h
  have := mul_le_mul_of_nonneg_left i (show 0≤10*x by grind)
  exact ⟨N,tick hc hk p z (le_refl _) cut model j eq v list h w (Or.inr a) y,by grind⟩

#print axioms oneSide
#print axioms short

end Horizon
end Prism
