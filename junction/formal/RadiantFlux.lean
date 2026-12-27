import RadiantBasic
import JunctionLinkBoundary

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments Clear ArmAbs
namespace Radiant
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w K L X Y p q : R} {i j n : Nat}
variable {E f g A B : R → R} {α β : Nat → R}

open YLow Prism.JunctionLink
variable {ρ : R → R} {T U : R → Jet R}

/-- The homogeneous response follows directly from the leaf flux law.
Only pointwise constancy on the actual closed interval is used. -/
theorem flux (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (p₀ : EndData L ρ T) (hl : 0≤L) (hp : 0<h) (flat : ∀ t, Inside L t → ρ t=h^2) (hz : 0<z) :
    (T (z^2)).v*C E z (h*L) = h*(S E z (h*L)*z⁻¹) := by
  obtain ⟨F,G,k,i,j,o⟩ := p₀.leaf _ (sq_nonneg (a:=z)) 1
  have m := Arbor.homogeneousEdge k
  have n : Arbor.Hom L ((h*z)^2) (fun _=>1) F G := by
    have eq : ∀ x, Inside L x → z^2*ρ x*F x=(h*z)^2*1*F x := by
      intro x hx; rw [flat _ hx];grind
    exact ⟨m.value,m.deriv.eq hc (m.deriv.ok.agree (fun t ht => (eq t ht).symm)) eq⟩
  have q₀ := (Clear.evaluate hc e (mul_pos hp hz) hl n).2
  rw [o,i,show G 0= -(z^2*(T (z^2)).v) by grind] at q₀
  have eq₁ : C E (h*z) L=C E z (h*L) := by unfold C; rw [show h*z*L=z*(h*L) by grind]
  have eq₂ : S E (h*z) L=S E z (h*L) := by unfold S; rw [show h*z*L=z*(h*L) by grind]
  rw [eq₁,eq₂] at q₀
  have v : z^2*(h*(S E z (h*L)*z⁻¹))=h*z*S E z (h*L) := by
    rw [show z^2*(h*(S E z (h*L)*z⁻¹))=h*z*S E z (h*L)*(z*z⁻¹) by grind,
      Field.mul_inv_cancel (by grind)]
    grind
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left (power_pos hz 2)).mp <;> grind

theorem additions (e : Switch.BM.Exponential E) (z x y : R) :
    S E z (x+y)+S E z (x-y)=2*S E z x*C E z y ∧
    S E z (x+y)-S E z (x-y)=2*C E z x*S E z y := by
  have l := (Clear.sym e z x y).2
  have r := (Clear.sym e z x (-y)).2
  have v : S E z (-y)= -S E z y := by
    unfold S; rw [show z*(-y)= -(z*y) by grind,show - -(z*y)=z*y by grind]; grind
  rw [evenC,v,show x+ -y=x-y by grind] at r
  grind

theorem combine (e : Switch.BM.Exponential E) (hz : 0<z) {k : R}
    (i : r*C E z x = h*(S E z x*z⁻¹)) (j : s*C E z y = k*(S E z y*z⁻¹))
    (a b c d : R) :
    a*(C E z (x+y)+C E z (x-y))+h*b*(S E z (x+y)*z⁻¹+S E z (x-y)*z⁻¹)+
      k*c*(S E z (x+y)*z⁻¹-S E z (x-y)*z⁻¹)+h*k*d*(C E z (x+y)-C E z (x-y)) =
    (a+b*r+(c+d*(z^2*r))*s)*(C E z (x+y)+C E z (x-y)) := by
  obtain ⟨A₁,A₂⟩ := doubleC e z x y
  obtain ⟨u₁,u₂⟩ := additions e z x y
  have j₁ : h*b*(S E z (x+y)*z⁻¹+S E z (x-y)*z⁻¹)=b*r*(2*C E z x*C E z y) := by
    rw [show S E z (x+y)*z⁻¹+S E z (x-y)*z⁻¹=(S E z (x+y)+S E z (x-y))*z⁻¹ by grind,u₁,
      show b*r*(2*C E z x*C E z y)=2*b*(r*C E z x)*C E z y by grind,i]
    grind
  have j₂ : k*c*(S E z (x+y)*z⁻¹-S E z (x-y)*z⁻¹)=c*s*(2*C E z x*C E z y) := by
    rw [show S E z (x+y)*z⁻¹-S E z (x-y)*z⁻¹=(S E z (x+y)-S E z (x-y))*z⁻¹ by grind,u₂,
      show c*s*(2*C E z x*C E z y)=2*c*(s*C E z y)*C E z x by grind,j]
    grind
  have j₃ : d*(z^2*r)*s*(2*C E z x*C E z y)=h*k*d*(2*S E z x*S E z y) := by
    rw [show d*(z^2*r)*s*(2*C E z x*C E z y)=2*d*z^2*(r*C E z x)*(s*C E z y) by grind,i,j]
    rw [show 2*d*z^2*(h*(S E z x*z⁻¹))*(k*(S E z y*z⁻¹))=
      h*k*d*(2*S E z x*S E z y)*(z*z⁻¹)^2 by grind,Field.mul_inv_cancel (by grind)]
    grind
  rw [j₁,j₂,←A₁,←A₂,←j₃]
  grind

end Radiant

