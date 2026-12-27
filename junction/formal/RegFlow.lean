import RegSubstitute
import RegSign
import RegIntegral
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

variable {β Q : R → R}
/-- Unit applied flux in cumulative mass coordinates. -/
structure Flow (n : R) (β : R → R) (r Z : R) (g q : R → R) : Prop where
  unit : q 0=1
  finish : q n=0
  left : g 0=Z
  one : Pr n q (fun t => -g t)
  two : Pr n g (fun t => -r*(β t*q t))
  sign : ∀ x, Inside n x → 0 ≤ g x ∧ 0 ≤ q x

namespace Solver
variable {d : Segment w L K} (p : Solver d)

theorem vPr (hr : 0 ≤ r) :
    Pr L (p.f r).val (fun t => -r*(d.tail (p.f r)).val t) := by
  have hc := d.complete
  let X := p.f r
  have z : d.Strong r X one := p.equation r hr one
  have eq (t : R) (ht : Inside L t) : X.val t=1-r*(d.green X).val t := by
    have h : X.val t+r*(d.green X).val t=1 := z t ht
    grind
  apply (((Pr.const hc 1).minus ((d.greenD X).scale hc r) hc).change eq).eq hc
    ((d.greenD X).ok.scale (-r))
  intro t _; grind

theorem normalized (hr : 0 ≤ r) :
    ∃ g q, Flow d.mass d.beta r (p.model.rho r)⁻¹ g q := by
  have hc := d.complete
  let X := p.f r
  let Z := (p.model.rho r)⁻¹
  have u : 0 < Z := inv_pos_iff.mpr (p.rhoPositive hr)
  let T := (d.tail X).val
  let g := fun a => Z*X.val (d.space a)
  let q := fun a => Z*T (d.space a)
  have vg := (d.back X.property).scale Z
  have vq := (d.back (d.tail X).property).scale Z
  have i : p.model.rho r=J w X one L := by
    rw [p.agrees hr X (p.equation _ hr one),jsym]
    rfl
  refine ⟨g,q,?_,?_,?_,?_,?_,?_⟩
  · unfold q T Z
    rw [d.first,d.tailL,←i,Field.inv_mul_cancel (by have := p.rhoPositive hr; grind)]
  · unfold q T
    rw [d.last,d.tailR]; grind
  · obtain ⟨_,_,l,_,_⟩ := p.traces hr
    unfold g X
    rw [d.first,l]
    exact Semiring.mul_one _
  · have y : Pr d.mass (fun a => T (d.space a)) (fun a => (-1)*X.val (d.space a)) := by
      apply d.transfer (d.tailD X) ((d.back X.property).scale (-1))
      intro a h
      rw [d.right h]
      grind
    rw [show (fun t => -g t)=(fun t => (-1)*(Z*X.val (d.space t))) by
      funext t; unfold g; grind]
    exact (y.scale hc Z).eq hc (vg.scale (-1)) (by intros; grind)
  · apply ((d.substitute (p.vPr hr)).scale hc Z).eq hc ((d.betaReg.mul vq).scale (-r))
    intro t _
    unfold wt X; grind
  intro a h
  exact ⟨mul_nonneg (le_of_lt u) (p.nn hr (d.spec h).1),
    mul_nonneg (le_of_lt u) (p.tail_nn hr (d.spec h).1)⟩

#print axioms normalized
end Solver

end Short.RI
