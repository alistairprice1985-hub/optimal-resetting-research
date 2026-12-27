import SpecLinear
import SpecFlow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable (p : Segment w L K) (X : Test L)
variable {S C U : Test L}
theorem determinant (inv : r*s=1) (v : Edge w L (-r) 0 U.val g) (i : Inside L t) :
    (p.green X).val t*g t-U.val t*(p.tail X).val t =
      -(p.A X one)*U.val 0+(-r)*J w (Spec.add (p.green X) (-s) X) U t := by
  have h := p.complete
  obtain ⟨f,u,q⟩ := v.second
  let D := Spec.add (p.green X) (-s) X
  have e := (((p.greenD X).product u h).minus (v.first.product (p.tailD X) h) h).eq h
    ((jm p.speed.variation D U).scale (-r)) (by
      intro z j
      unfold flux mult D Spec.add
      rw [q _ j]
      have := congrArg (fun a => a*(w z*X.val z*U.val z)) inv
      grind)
  have z := e.eqn t i
  rw [p.greenL,p.tailL,(jm p.speed.variation D U).scaleI h (-r) i] at z
  change _ = -(J w X one L)*U.val 0+(-r)*I (mult w D U) t
  grind

theorem resolvent (inv : r*s=1) (c : Edge w L (-r) 0 C.val u)
    (v : Edge w L (-r) 0 S.val g) (c0 : C.val 0=1) (c1 : u 0=0)
    (s0 : S.val 0=0) (s1 : g 0=1) (i : Inside L t) :
    let D := Spec.add (p.green X) (-s) X
    (p.green X).val t-p.A X one*S.val t =
      r*(S.val t*J w D C t-C.val t*J w D S t) := by
  have d := p.determinant X inv c i
  have f := p.determinant X inv v i
  have l := c.wronskian v i
  rw [c0] at d
  rw [s0] at f
  rw [c0,c1,s0,s1] at l
  have := congrArg (fun b => b*(p.green X).val t) l
  have := congrArg (fun b => b*S.val t) d
  have := congrArg (fun b => b*C.val t) f
  grind
#print axioms resolvent
end Segment

end Short.RI
