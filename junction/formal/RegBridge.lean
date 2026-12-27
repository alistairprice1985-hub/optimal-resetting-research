import RegReach
import RegLayer
import RegPoint
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

variable {Z : Coexist.Params R} {H : R}
theorem shortLoad (hc : CompleteUnit R) (ha : 0 < Z.a) (l : Z.L=4*Z.a)
    (h : Z.L < 1) {d : Segment (layer Z.a Z.L Z.K) Z.L H} (p : Solver d)
    (hr : 0 ≤ r) (u : Band.Reflects Z.L (Band.shortArm Z) (Band.nearTail Z) r x) :
    x=p.model.rho r := by
  have i := Band.plainRules hc (show Coexist.Inside 1 Z.a from ⟨by grind,by grind⟩)
    (show Z.a ≤ Z.L by grind)
  have j := Band.plainRules hc (show Coexist.Inside 1 Z.L from ⟨by grind,by grind⟩)
    (le_refl _)
  have m : Band.Rules Z.L (Band.shortArm Z) (Band.nearTail Z) := Band.combine Z.K i j i
  apply p.load (le_of_lt h) _ hr ((Band.reflectsIff hc m).mp u)
  intro f v
  rw [layerIntegral hc (show Inside Z.L Z.a from ⟨by grind,by grind⟩)
    (endpoint (by grind : 0 ≤ Z.L)) ((ofBV v).restrict (le_of_lt h))]
  unfold Band.shortArm
  grind

theorem longLoad (hc : CompleteUnit R) (hy : 0 < y) (ht : 0 < Z.t) (h : y+Z.t < 1)
    {d : Segment (layer y (y+Z.t) H) 1 H} (p : Solver d)
    (hr : 0 ≤ r) (u : Band.Reflects 1 (Asym.longBand Z H y) (Asym.longTail Z H y) r x) :
    x=p.model.rho r := by
  have m : Band.Rules 1 (Asym.longBand Z H y) (Asym.longTail Z H y) :=
    Band.combine (H-1) (Band.plainRules hc ⟨zero_le_one,le_refl _⟩ (le_refl _))
      (Band.plainRules hc ⟨by grind,by grind⟩ (by grind))
      (Band.plainRules hc ⟨by grind,by grind⟩ (by grind))
  apply p.load (le_refl _) _ hr ((Band.reflectsIff hc m).mp u)
  intro f v
  exact (layerIntegral hc ⟨le_of_lt hy,by grind⟩ ⟨by grind,le_of_lt h⟩ (ofBV v) H).symm

#print axioms shortLoad
#print axioms longLoad

end Short.RI
