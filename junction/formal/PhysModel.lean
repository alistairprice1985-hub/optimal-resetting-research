import PhysNorm
import PhysGeom
import PhysBoundary
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t a b m L K : R} {u v w : R → R}

/-- A solution operator for each physical rate, constructed by variation
of parameters from the two ordinary initial conditions. -/
structure Solver (d : Segment w L K) where
  get : R → Test R → Test R
  weak : ∀ r, 0 ≤ r → ∀ x y, d.A (get r x) y+r*d.B (get r x) y=d.B x y
  physical : ∀ r, 0 ≤ r → ∃ u v,
    Segment.Reflect w L r (Segment.value r (get r one)) u v

variable {d : Segment w L K}

theorem fromTransfer (d : Segment w L K) {C S : R → R → R}
    (p : Transfer L w C S) : Nonempty (Solver d) := by
  classical
  let h := fun r hr => Fund.make (r:=r) d.complete d.len p hr
  let f := fun (r : R) (x : Test R) => if hr : 0 ≤ r then
    d.resolve x (Classical.choose (h r hr)) else one
  refine ⟨f,?_,?_⟩
  · intro r hr x y
    dsimp only [f]
    rw [dif_pos hr]
    exact d.weak x y _
  intro r hr
  dsimp only [f]
  rw [dif_pos hr]
  exact ⟨_,_,d.reflect _⟩

namespace Solver
variable (p : Solver d)
noncomputable def f (r : R) := Segment.value r (p.get r one)

theorem f0 : p.f 0=one := by
  apply Subtype.ext
  funext t
  change 1-0*(p.get 0 one).val t=1
  grind

theorem law (hr : 0 ≤ r) (y : Test R) : d.A (p.f r) y+r*d.B (p.f r) y=d.A one y := by
  obtain ⟨_,_,h⟩ := p.physical r hr
  exact d.weakBoundary _ _ h

noncomputable def model : Arm (Test R) R where
  A := d.A
  B := d.B
  a := d.formA
  b := d.formB
  C := L*d.mass
  c := le_of_lt (mul_pos d.len d.massPositive)
  op := d.bounded
  f := p.f
  g := fun r => p.get r (p.f r)
  j := fun r => p.get r (p.get r (p.f r))
  base := fun r hr y => by rw [p.f0]; exact p.law hr y
  next := fun r hr y => p.weak r hr (p.f r) y
  again := fun r hr y => p.weak r hr (p.get r (p.f r)) y

theorem atZero : p.model.mass=d.mass := by
  change d.A (p.f 0) (p.f 0)=_
  rw [p.f0,d.oneA]

theorem geometry : p.model.Geometry K L := by
  have q : p.model.loss 0=d.B one one := by
    change d.B (p.f 0) (p.f 0)=_
    rw [p.f0]
  unfold Green.Arm.Geometry
  rw [p.atZero,q]
  exact ⟨_,_,d.revMass,d.revIntegral⟩

theorem agrees (hr : 0 ≤ r) {x : Test R} (h : Segment.Reflect w L r x u v) :
    p.model.rho r=d.A one x := by
  have l := d.weakBoundary x (p.f r) h
  have m := p.law hr x
  rw [d.formA.sym x (p.f r),d.formB.sym x (p.f r)] at l
  change d.A (p.f 0) (p.f r)=d.A one x
  rw [p.f0]
  grind

theorem flux (hr : 0 ≤ r) {x : Test R} (h : Segment.Reflect w L r x u v) :
    -u 0=r*p.model.rho r := by
  rw [p.agrees hr h]
  exact d.flux x h

#print axioms fromTransfer
#print axioms geometry
#print axioms flux
end Solver
end Short.Phys
