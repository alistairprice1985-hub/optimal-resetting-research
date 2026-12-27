import ArborSegment
import ArborCount
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open Bridge DiskProof
variable {m : Table R} {w₀ w₁ w₂ : R → R} {φ : R → R} {ν τ : Nat → R}

/-- Real-axis transfer identities. Both oriented path blocks are
    fundamental matrices of regulated differential equations. -/
structure AxisData (w₀ w₁ w₂ : R → R) (b c d e K : R)
    (m : Table R) (r z : R) : Prop where
  formula : ∃ a l u v P x y, AxisOrPoint b w₀ r a u ∧
    Axis c (fun t => w₀ (b+t)) r l v ∧ z=a+l ∧
    0<P.v ∧ (High.fullC u v).v=1+r*P.v ∧ (High.fullC u v).d=P.v+r*P.d ∧
    Reflector w₁ d K r x ∧ Reflector w₂ e K r y ∧
    jet m r = YLow.mean r P (High.fullS u v) (High.via u v) (High.both u v) x y

theorem Geometry.transfer (p : Geometry w₀ w₁ w₂ b c d e K m)
    (hc : CompleteUnit R) (h : AxisData w₀ w₁ w₂ b c d e K m r z)
    (hr : 0<r) : Path w₁ w₂ d e K m r z := by
  obtain ⟨a,l,u,v,P,x,y,H,J,t⟩ := h.formula
  obtain ⟨i,j,k,_⟩ := p.lengths
  have f := p.floor.1
  have b1 : b≤1 := by grind
  have T : Density b w₀ :=
    ⟨f.variation.restrict b1,fun _ h => f.floor _ ⟨h.1,le_trans h.2 b1⟩⟩
  exact ⟨a,l,u,v,P,x,y,H.segment hc T hr,J.segment hc (regSuffix f i k) j hr,t⟩

/-- The remaining spectral and complex hypotheses are explicit in
    SpectrumData, AxisData and Crossing. No survival comparison,
    lower detector, energy-contact, or arm jet mixture is required
    as an extra hypothesis in the real-variable proof. -/
theorem full (hc : CompleteUnit R) (hk : 1≤K) (ha : 12800≤A) (hd : 1≤D)
    (geom : Geometry w₀ w₁ w₂ b c d e K m)
    (s : SpectrumData K ν φ)
    (path : ∀ r, 0<r → AxisData w₀ w₁ w₂ b c d e K m r (φ r))
    (der : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n t τ)
    (input : ∀ [Euclidean R], ∀ r Z, 0<r → 1≤K*r → r≤384 → 2*φ r=3 →
      Z^2=K*r → 1≤Z → Crossing w₁ w₂ b c d e r K Z A D m n) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 :=
  count hc hk ha hd geom s (fun r p => geom.transfer hc (path r p) p) der roots input

#print axioms full

end Arbor
