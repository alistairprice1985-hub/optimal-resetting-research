import SpecDet
import SpecTail
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Spec
theorem double (x y : R) : (x-y)^2 ≤ 2*(x^2+y^2) := by
  have := sq_nonneg (a:=x+y)
  grind
theorem timesSq (x y : R) : (x*y)^2=x^2*y^2 := by grind
theorem bdd (_a : 0≤m) (b : -m≤x ∧ x≤m) : x^2≤m^2 := by
  have := mul_nonneg (show 0≤m+x by grind) (show 0≤m-x by grind)
  grind
theorem prodSq {u v : R} (a : x^2≤u) (b : y^2≤v) : (x*y)^2≤u*v := by
  rw [timesSq]
  exact YLow.product sq_nonneg sq_nonneg a b
end Spec
namespace Segment
variable (p : Segment w L K)
variable {S C : Test L}
theorem shadowBound (inv : r*s=1) (c : Edge w L (-r) 0 C.val u)
    (v : Edge w L (-r) 0 S.val g) (c0 : C.val 0=1) (c1 : u 0=0)
    (s0 : S.val 0=0) (s1 : g 0=1) :
    ∃ H, 0 ≤ H ∧ ∀ X,
      let D := Spec.add (p.green X) (-s) X
      let E := Spec.add (p.green X) (-(p.A X one)) S
      p.A E E ≤ H*p.A D D := by
  obtain ⟨a,h,k⟩ := C.property.bound
  obtain ⟨b,j,l⟩ := S.property.bound
  let B := r^2*(2*(b^2*p.A C C+a^2*p.A S S))
  have bp : 0≤B := by
    have := mul_nonneg (sq_nonneg (a:=b)) (p.formA.nonneg C)
    have := mul_nonneg (sq_nonneg (a:=a)) (p.formA.nonneg S)
    exact mul_nonneg sq_nonneg (by grind)
  refine ⟨B*p.mass,mul_nonneg bp (le_of_lt p.massPositive),?_⟩
  intro X
  let D := Spec.add (p.green X) (-s) X
  let E := Spec.add (p.green X) (-(p.A X one)) S
  have e : ∀ t, Inside L t → (E.val t)^2 ≤ B*p.A D D := by
    intro t i
    have z := p.resolvent X inv c v c0 c1 s0 s1 i
    have g' : E.val t=r*(S.val t*J w D C t-C.val t*J w D S t) := by
      change (p.green X).val t+ -(p.A X one)*S.val t=_
      rw [show -(p.A X one)*S.val t= -(p.A X one*S.val t) by grind]
      rw [show (p.green X).val t+ -(p.A X one*S.val t)=(p.green X).val t-p.A X one*S.val t by grind]
      exact z
    rw [g',Spec.timesSq]
    have d := Spec.prodSq (Spec.bdd (le_of_lt j) (l t i)) (p.partialCS D C i)
    have m := Spec.prodSq (Spec.bdd (le_of_lt h) (k t i)) (p.partialCS D S i)
    have f := Spec.double (S.val t*J w D C t) (C.val t*J w D S t)
    have q : (S.val t*J w D C t-C.val t*J w D S t)^2 ≤
        2*(b^2*p.A C C+a^2*p.A S S)*p.A D D := by grind
    have := mul_le_mul_of_nonneg_left q (sq_nonneg (a:=r))
    unfold B
    grind
  have g' := p.squareBound E _ e
  change p.A E E ≤ B*p.mass*p.A D D
  grind

def Estimate (s : R) (S : Test L) (H : R) : Prop :=
  ∀ X Y, let D := Spec.add (p.green X) (-s) X; (s*p.A X Y-p.A X one*p.A S Y)^2 ≤ H*p.A D D*p.A Y Y

theorem estimate (inv : r*s=1) (c : Edge w L (-r) 0 C.val u)
    (v : Edge w L (-r) 0 S.val g) (c0 : C.val 0=1) (c1 : u 0=0)
    (s0 : S.val 0=0) (s1 : g 0=1) : ∃ H, 0<H ∧ p.Estimate s S H := by
  obtain ⟨H,h,j⟩ := p.shadowBound inv c v c0 c1 s0 s1
  refine ⟨2*(H+1),by grind,?_⟩
  intro X Y
  let D := Spec.add (p.green X) (-s) X
  let E := Spec.add (p.green X) (-(p.A X one)) S
  have e : s*p.A X Y-p.A X one*p.A S Y=p.A E Y-p.A D Y := by
    unfold E D
    rw [p.addA,p.addA]
    grind
  rw [e]
  have l := le_trans (p.formA.cs E Y) (mul_le_mul_of_nonneg_right (j X) (p.formA.nonneg Y))
  have := p.formA.cs D Y
  have := Spec.double (p.A E Y) (p.A D Y)
  change _ ≤ 2*(H+1)*p.A D D*p.A Y Y
  grind

#print axioms estimate
end Segment

end Short.RI
