import SpecCoeff
import SpecTrace
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable (p : Segment w L K)
theorem sumOfCoefficients {v : Nat → R} (X : Test L)
    (u : 0<a) (h : ∀ i, 0≤v i) (e : ∀ i, v i=a*(p.A one (p.mode i)*p.A (p.mode i) X)) :
    High.Sum v (a*p.A one X) := by
  apply Spec.sumScale (p.expansion X ?_) u e
  intro i
  apply (mul_le_mul_iff_of_pos_left u).mp
  rw [←e]
  have := h i
  grind
end Segment

namespace Solver
variable {p : Segment w L K} (q : Solver p)
noncomputable def scaledJet (r : R) : YLow.Jet R :=
  ⟨K⁻¹*q.model.rho (K⁻¹*r), -((K⁻¹)^2*q.model.loss (K⁻¹*r)),
    2*((K⁻¹)^3*q.model.energy (K⁻¹*r))⟩

/-- The entire positive pole expansion at every nonnegative scaled rate,
including both derivatives. No spectral theorem or modal identity is assumed. -/
theorem mixture (hr : 0≤r) : High.Mixture r p.poles (p.term r) (q.scaledJet r) := by
  have k := inv_pos_iff.mpr p.bound
  obtain ⟨a,b,c⟩ := q.modelTest (mul_nonneg (le_of_lt k) hr)
  have t : 0<(K⁻¹)^2 := sqPos (by grind)
  have j : 0<(K⁻¹)^3 := by have := mul_pos t k; grind
  refine ⟨p.polesPos,p.termNN hr,?_,?_,_,rfl,?_⟩
  · change High.Sum _ (K⁻¹*q.model.rho (K⁻¹*r))
    rw [←a]
    exact p.sumOfCoefficients _ k (p.termNN hr) (q.coeff hr)
  · change High.Sum _ (-(-((K⁻¹)^2*q.model.loss (K⁻¹*r))))
    rw [show ∀ x : R, -(-x)=x by intro x; grind,←b]
    exact p.sumOfCoefficients _ t
      (fun i => mul_nonneg (p.termNN hr i) (le_of_lt (p.factorPos hr i))) (q.coeffD hr)
  change High.Sum _ ((K⁻¹)^3*q.model.energy (K⁻¹*r))
  rw [←c]
  exact p.sumOfCoefficients _ j
    (fun i => mul_nonneg (p.termNN hr i) sq_nonneg) (q.coeffDD hr)

theorem modes (hr : 0≤r) :
    High.Sum (fun i => p.weight i*(p.poles i+r)⁻¹) (K⁻¹*q.model.rho (K⁻¹*r)) :=
  (q.mixture hr).val

#print axioms mixture
#print axioms modes
end Solver

end Short.RI
