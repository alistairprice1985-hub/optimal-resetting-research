import Global
import Renewal

/- Two main results for instantaneous restart. See FORMAL.md. -/
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Upper
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
open Sharp Mixture

/-- Full sharpness statement at N=m+3. There is one fixed serial generator
    and a single affine family of positive starting laws. We quantify the
    limit by relative error in the (N-2)nd power, uniformly over all optimizers. -/
theorem serialSharp (hc : CompleteUnit R) (m : Nat) :
    ∃ (a : R) (xs ys : List R), 0 < a ∧ xs.length=m+3 ∧ ys.length=m+3 ∧
     (∀ t : R, -1 ≤ t → t ≤ 1 →
       let ws := affine t xs ys
       ws.length=m+3 ∧ (∀ w ∈ ws, 0 < w) ∧ ws.sum=1 ∧ duration a ws=1 ∧
       ∀ r : R, 0 ≤ r → ∀ M : R, steps a r M 0 ws = M ↔ M = objective a xs ys t r) ∧
     (∀ t : R, -1 ≤ t → t ≤ 0 → ∀ r : R, 0 < r →
       objective a xs ys t 0 < objective a xs ys t r) ∧
     (∀ t : R, 0 < t → 2*t < 1 → ∃ r, Minimizes (objective a xs ys t) r) ∧
     (∀ u : R, 0 < u → ∃ δ : R, 0 < δ ∧ ∀ t r : R,
       0 < t → t < δ → Minimizes (objective a xs ys t) r →
       0 < r ∧ r < u ∧ -(u*t) ≤ ((m+1:Nat):R)*r^(m+1)+r^(m+1)-t ∧
       ((m+1:Nat):R)*r^(m+1)+r^(m+1)-t ≤ u*t) := by
  obtain ⟨a,xs,ys,ha,lx,ly,w,hzero,hpos,hlim⟩ := sharp hc m
  refine ⟨a,xs,ys,ha,lx,ly,?_,hzero,hpos,hlim⟩
  intro t lo hi
  obtain ⟨l,p,s,h⟩ := w t lo hi
  exact ⟨l,p,s,h,fun r hr M => uniqueMean ha hr xs ys t M s p⟩

end Upper
#print axioms FirstStep.globalBound
#print axioms Upper.serialSharp
