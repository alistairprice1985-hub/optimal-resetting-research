import TreeModel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r a b c L K s e t x y m n q : R} {f g u v w h j : R → R}
variable {L₁ L₂ K₁ K₂ : R} {w₁ w₂ : R → R}

theorem solverExists (d : Segment w L K) : Nonempty (Solver d) := by
  obtain ⟨_,_,p⟩ := transferExists d.complete (le_of_lt d.len) d.speed
  exact fromTransfer d p

namespace Solver
variable {d : Segment w L K} (p : Solver d)

theorem traces (hr : 0 ≤ r) :
    ∃ u, Trace w L r (p.f r).val u ∧ (p.f r).val 0=1 ∧ u L=0 ∧
      -u 0=r*p.model.rho r := by
  obtain ⟨u,v,q⟩ := p.physical r hr
  exact ⟨u,⟨q.first,v,q.second,q.ode⟩,q.start,q.stop,p.flux hr q⟩

theorem leaf (hr : 0 ≤ r) (y : R) : Leaf w L r 0 y (r*p.model.rho r*y) := by
  obtain ⟨u,j,i,k,l⟩ := p.traces hr
  refine ⟨_,_,edgeScaled j y,?_,?_,?_⟩
  · unfold scale; rw [i]; grind
  · unfold scale; rw [←l]; grind
  · unfold scale; rw [k]; grind

theorem force (hr : 0 ≤ r) (q : Leaf w L r 0 y m) : m=r*p.model.rho r*y := by
  obtain ⟨f,g,z,t,a,b⟩ := q
  obtain ⟨u,j,i,k,l⟩ := p.traces hr
  have e := z.trace.wronskian d.complete j (endpoint (le_of_lt d.len))
  rw [k,b,t,i] at e
  rw [←l]
  grind

theorem noFlux (d : Segment w L K) (hr : 0 ≤ r) (q : Leaf w L r 0 0 m) : m=0 := by
  obtain ⟨z⟩ := solverExists d
  rw [z.force hr q]
  grind

end Solver

theorem zeroTrace : Trace w L r (fun _ => 0) (fun _ => 0) := by
  refine ⟨D.const 0,_,D.const 0,?_⟩
  intros; grind

theorem kills (hc : CompleteUnit R) (speed : Speed 1 w)
    (d : Segment w₁ L₁ K₁) (e : Segment w₂ L₂ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) (hr : 0 ≤ r)
    (z : Tree w w₁ w₂ b c L₁ L₂ r 0 0 t) : t=0 := by
  obtain ⟨f,g,u,v,i,j,a,k,o,p,q⟩ := z
  obtain ⟨_,_,P⟩ := transferExists hc zero_le_one speed
  obtain ⟨_,_,Q⟩ := transferExists hc (le_of_lt hl) (suffix speed hb unit)
  have l := i.trace.agree hc (P.restrict (show b ≤ 1 by grind)) hr zeroTrace a
    (Solver.noFlux d hr p) (endpoint hb)
  rw [l.1] at k q
  have v0 : v 0=0 := by
    have := Solver.noFlux e hr q
    obtain ⟨_,_⟩ := l
    grind
  exact o.symm.trans (j.trace.agree hc Q hr zeroTrace k v0 (endpoint (le_of_lt hl))).1

theorem only (hc : CompleteUnit R) (speed : Speed 1 w)
    (d : Segment w₁ L₁ K₁) (e : Segment w₂ L₂ K₂)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) (hr : 0 ≤ r)
    (p : Mean w w₁ w₂ b c L₁ L₂ r x) (q : Mean w w₁ w₂ b c L₁ L₂ r y) : x=y := by
  have z := Tree.sub p q
  rw [show (0:R)-0=0 by grind] at z
  have := kills hc speed d e hb hl unit hr z
  grind

#print axioms solverExists
#print axioms only
end Short.Phys
