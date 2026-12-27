import SpecAlgebra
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
noncomputable def term (r : R) (i : Nat) := p.weight i*(p.poles i+r)⁻¹
theorem factorPos (hr : 0≤r) (i : Nat) : 0<(p.poles i+r)⁻¹ :=
  inv_pos_iff.mpr (by have := p.polesPos i; grind)
theorem termNN (hr : 0≤r) (i : Nat) : 0≤p.term r i :=
  mul_nonneg (p.weightNN i) (le_of_lt (p.factorPos hr i))

theorem modeTest (i : Nat) (Y : Test L) : p.B Y (p.mode i)=p.tau i*p.A (p.mode i) Y := by
  rw [p.formB.sym,(p.modeEigen i).test]
theorem stepTest (hr : 0≤r) (i : Nat) {X Y : Test L}
    (a : ∀ Z, p.A Y Z+K⁻¹*r*p.B Y Z=p.B X Z) :
    K⁻¹*p.A (p.mode i) Y=p.A (p.mode i) X*(p.poles i+r)⁻¹ := by
  have e := a (p.mode i)
  rw [p.modeTest,p.modeTest,p.formA.sym] at e
  exact Spec.stepEq (p.polesPos i) p.bound (p.poleTau i) e hr
end Segment

namespace Solver
variable {p : Segment w L K} (q : Solver p)
theorem coeff (hr : 0≤r) (i : Nat) :
    p.term r i=K⁻¹*(p.A one (p.mode i)*p.A (p.mode i) (q.f (K⁻¹*r))) := by
  have a := q.law (mul_nonneg (le_of_lt (inv_pos_iff.mpr p.bound)) hr) (p.mode i)
  rw [p.modeTest,p.formA.sym (q.f _)] at a
  exact (Spec.startEq (p.polesPos i) p.bound (p.poleTau i) a hr (p.tauPos i)).symm

theorem coeffD (hr : 0≤r) (i : Nat) :
    p.term r i*(p.poles i+r)⁻¹ =
    (K⁻¹)^2*(p.A one (p.mode i)*p.A (p.mode i) (q.model.g (K⁻¹*r))) := by
  have k := mul_nonneg (le_of_lt (inv_pos_iff.mpr p.bound)) hr
  have a := p.stepTest hr i (X:=q.f (K⁻¹*r)) (Y:=q.model.g (K⁻¹*r))
    (q.model.next _ k)
  rw [q.coeff hr i]
  have := congrArg (fun x => (K⁻¹*p.A one (p.mode i))*x) a
  grind

theorem coeffDD (hr : 0≤r) (i : Nat) :
    p.term r i*((p.poles i+r)⁻¹)^2 =
    (K⁻¹)^3*(p.A one (p.mode i)*p.A (p.mode i) (q.model.j (K⁻¹*r))) := by
  have k := mul_nonneg (le_of_lt (inv_pos_iff.mpr p.bound)) hr
  have a := p.stepTest hr i (X:=q.model.g (K⁻¹*r)) (Y:=q.model.j (K⁻¹*r))
    (q.model.again _ k)
  rw [show p.term r i*((p.poles i+r)⁻¹)^2=p.term r i*(p.poles i+r)⁻¹*(p.poles i+r)⁻¹ by grind,
    q.coeffD hr i]
  have := congrArg (fun x => ((K⁻¹)^2*p.A one (p.mode i))*x) a
  grind

theorem modelTest (hr : 0≤r) :
    p.A one (q.f r)=q.model.rho r ∧ p.A one (q.model.g r)=q.model.loss r ∧
      p.A one (q.model.j r)=q.model.energy r := by
  have a (Y : Test L) : p.A one Y=p.A (q.f r) Y+r*p.B (q.f r) Y := (q.law hr Y).symm
  refine ⟨?_,?_,?_⟩
  · change _=p.A (q.f 0) (q.f r)
    rw [q.f0]
  · rw [a,p.formA.sym,p.formB.sym]
    exact q.model.next _ hr (q.f r)
  rw [a,p.formA.sym,p.formB.sym]
  change _=p.B (q.f r) (q.model.g r)
  rw [p.formB.sym (q.f r)]
  exact q.model.again _ hr (q.f r)

#print axioms modelTest
end Solver

end Short.RI
