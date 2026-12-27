import RegResolve
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {w : R → R}

/-- A solution operator for the regulated physical segment. -/
structure Solver (p : Segment w L K) where
  get : R → Test L → Test L
  initial : ∀ Z, get 0 Z=Z
  equation : ∀ r, 0 ≤ r → ∀ Z, p.Strong r (get r Z) Z

theorem solverExists (p : Segment w L K) : Nonempty (Solver p) := by
  classical
  let q := fun (r : R) (Z : Test L) =>
    if h : 0 < r then Classical.choose (p.existsStrong Z (le_of_lt h)) else Z
  refine ⟨q,?_,?_⟩
  · intro Z
    unfold q; rw [dif_neg (by grind)]
  intro r hr Z
  unfold q
  split
  · next h => exact Classical.choose_spec (p.existsStrong Z (le_of_lt h))
  intro t _
  have : r=0 := by grind
  rw [this]
  grind

variable {p : Segment w L K}
namespace Solver
variable (d : Solver p)
noncomputable def f (r : R) := d.get r one

theorem f0 : d.f 0=one := d.initial one

theorem law (hr : 0 ≤ r) (Y : Test L) :
    p.A (d.f r) Y+r*p.B (d.f r) Y=p.A one Y :=
  p.weak _ _ (d.equation _ hr one) _

theorem step (hr : 0 ≤ r) (X Y : Test L) :
    p.A (d.get r (p.green X)) Y+r*p.B (d.get r (p.green X)) Y=p.B X Y := by
  rw [p.weak _ _ (d.equation _ hr _),p.greenA]

noncomputable def model : Arm (Test L) R where
  A := p.A
  B := p.B
  a := p.formA
  b := p.formB
  C := L*p.mass
  c := le_of_lt (mul_pos p.len p.massPositive)
  op := p.bounded
  f := d.f
  g := fun r => d.get r (p.green (d.f r))
  j := fun r => d.get r (p.green (d.get r (p.green (d.f r))))
  base := fun _ hr y => by rw [d.f0]; exact d.law hr y
  next := fun _ hr _ => d.step hr _ _
  again := fun _ hr _ => d.step hr _ _

theorem atZero : d.model.mass=p.mass := by
  change p.A (d.f 0) (d.f 0)=_
  rw [d.f0,p.oneA]

theorem geometry : d.model.Geometry K L := by
  have q : d.model.loss 0=p.B one one := by
    change p.B (d.f 0) (d.f 0)=_
    rw [d.f0]
  unfold Green.Arm.Geometry
  rw [d.atZero,q]
  exact ⟨_,_,p.revMass,p.revIntegral⟩

theorem agrees (hr : 0 ≤ r) (X : Test L) (h : p.Strong r X one) :
    d.model.rho r=p.A one X := by
  have l := p.weak _ _ h (d.f r)
  have m := d.law hr X
  rw [p.formA.sym X (d.f r),p.formB.sym X (d.f r)] at l
  change p.A (d.f 0) (d.f r)=p.A one X
  rw [d.f0]
  grind

#print axioms model
#print axioms geometry
end Solver
end Short.RI
