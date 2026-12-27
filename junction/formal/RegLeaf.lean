import RegTree
import RegBasis
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}
namespace Solver
variable {d : Segment w L K} (p : Solver d)
theorem traces (hr : 0 ≤ r) :
    ∃ u, Edge w L r 0 (p.f r).val u ∧ (p.f r).val 0=1 ∧ u L=0 ∧
      -u 0=r*p.model.rho r := by
  have hc := d.complete
  let X := p.f r
  have z : d.Strong r X one := p.equation r hr one
  have eq (t : R) (ht : Inside L t) : X.val t=1-r*(d.green X).val t := by
    have h : X.val t+r*(d.green X).val t=1 := z t ht
    grind
  have y : p.model.rho r=J w X one L := by
    rw [p.agrees hr X z,jsym]
    rfl
  refine ⟨fun t => -r*(d.tail X).val t,⟨hc,?_,_,(d.tailD X).scale hc (-r),?_⟩,?_,?_,?_⟩
  · apply (((Pr.const hc 1).minus ((d.greenD X).scale hc r) hc).change eq).eq hc
      ((d.greenD X).ok.scale (-r))
    intro t _; grind
  · intro t _
    change -r* -(w t*X.val t)=w t*(0+r*X.val t)
    grind
  · change X.val 0=1
    rw [eq _ ⟨le_refl _,le_of_lt d.len⟩,d.greenL]; grind
  · simp only [d.tailR]; grind
  simp only [d.tailL,y]; grind

theorem leaf (hr : 0 ≤ r) (y : R) : Leaf w L r 0 y (r*p.model.rho r*y) := by
  obtain ⟨u,j,i,k,l⟩ := p.traces hr
  refine ⟨_,_,j.map (b:=0) (s:=0) (q:=y) (by grind),?_,?_,?_⟩
  · unfold move; rw [i]; grind
  · unfold scale; rw [←l]; grind
  · unfold scale; rw [k]; grind

theorem force (hr : 0 ≤ r) (q : Leaf w L r 0 y m) : m=r*p.model.rho r*y := by
  obtain ⟨f,g,z,t,a,b⟩ := q
  obtain ⟨u,j,i,k,l⟩ := p.traces hr
  have e := z.wronskian j (endpoint (le_of_lt d.len))
  rw [k,b,t,i] at e
  rw [←l]
  grind

theorem noFlux (d : Segment w L K) (hr : 0 ≤ r) (q : Leaf w L r 0 0 m) : m=0 := by
  obtain ⟨z⟩ := solverExists d
  rw [z.force hr q]
  grind

end Solver


#print axioms Solver.force

end Short.RI
