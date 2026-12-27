import GreenDiff
import GreenNorm
import GeoExist
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Green
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {V : Type} {r s t h u v w m L K : R}

namespace Arm
variable (p : Arm V R)

theorem smooth : Curve p.X := by
  constructor
  · change D p.rho (fun r => -p.loss r)
    apply Mix.derivative
    intro r hr
    refine ⟨p.M r,p.m0 r,?_⟩
    intro h hs
    have e := p.expandRho hr hs
    have q := p.bound1 hs r
    have a := mul_le_mul_of_nonneg_left q.1 (sq_nonneg (a:=h))
    have b := mul_le_mul_of_nonneg_left q.2 (sq_nonneg (a:=h))
    grind
  · change D (fun r => -p.loss r) (fun r => 2*p.energy r)
    apply Mix.derivative
    intro r hr
    refine ⟨p.N r,p.n0 r,?_⟩
    intro h hs
    have e := p.expandLoss hr hs
    have q := p.bound2 hs r
    have a := mul_le_mul_of_nonneg_left q.1 (sq_nonneg (a:=h))
    have b := mul_le_mul_of_nonneg_left q.2 (sq_nonneg (a:=h))
    grind

theorem response : Response p.X := ⟨p.smooth,fun _ hr => p.tail hr⟩

/-- Mass and squared-tail identity in the physical coordinate measured
backwards from the reflecting endpoint. -/
def Geometry (K L : R) := ∃ g F, Geo.Mass g L K p.mass ∧ Geo.Integral g L (p.loss 0) F

theorem geometry (hc : CompleteUnit R) (d : p.Geometry K L)
    (cap : 9*K*L^2 ≤ 2) : 0 ≤ (p.X 0).v+12*(p.X 0).d := by
  obtain ⟨g,F,h,i⟩ := d
  have upper := Geo.upper hc h i
  apply massSlope (L:=L) h.pos h.total cap
  change 3*K*(-(-p.loss 0)) ≤ 3*K*p.mass^2*L-2*p.mass^3
  grind

variable {W : Type}
theorem unique (q : Arm W R) (hc : CompleteUnit R) (d : p.Geometry K L)
    (cap : 9*K*L^2 ≤ 2) {P S U T : R → Jet R}
    (a : PathMean P) (b : PathFactor S) (c : PathFactor U)
    (w : PathFactor T) (pos : ∀ r, 0 ≤ r → 0 < (U r).v) :
    Unimodal (profile P S U T p.X q.X) :=
  criterion hc a b c w pos p.response q.response (p.geometry hc d cap)

#print axioms response
#print axioms unique
end Arm
end Short.Green
