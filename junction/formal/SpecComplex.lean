import SpecFirst
import BridgeMakeArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Solver
open Bridge
variable [Bridge.Euclidean R] {p : Segment w L K} (q : Solver p)

/-- Spectral arm in the frequency variable multiplied by K. -/
noncomputable def bridgeArm (r : R) : Bridge.Arm R :=
  Bridge.Pole.arm p.poles p.weight r (q.scaledJet r)

theorem bridgeModes (h : 0≤r) : Bridge.Modes r (q.bridgeArm r) :=
  Bridge.Pole.build (w:=p.weight) p.complete h (q.mixture h)
    (fun _ _ e => p.polesMono e) p.escape

theorem bridgeTails (h : 0≤r) (n : Nat) : ∃ T, Bridge.Tails (q.bridgeArm r) r n T :=
  ⟨_,Bridge.Pole.makeTails (w:=p.weight) p.complete h (q.mixture h)
    (fun _ _ e => p.polesMono e) p.escape _⟩

theorem bridgeReal (r : R) (h : 0≤t) :
    (q.bridgeArm r).response (real t)=real (K⁻¹*q.model.rho (K⁻¹*t)) :=
  Bridge.Pole.realSum (w:=p.weight) p.polesPos h (p.termNN h) (q.modes h)

theorem onReal (r : R) (h : 0≤t) :
    (q.bridgeArm r).response (real (K*t))=real (K⁻¹*q.model.rho t) := by
  rw [q.bridgeReal r (mul_nonneg (le_of_lt p.bound) h),←Semiring.mul_assoc,
    Field.inv_mul_cancel (by have := p.bound; grind),Semiring.one_mul]

#print axioms bridgeTails
#print axioms bridgeModes
#print axioms onReal
end Solver

end Short.RI
