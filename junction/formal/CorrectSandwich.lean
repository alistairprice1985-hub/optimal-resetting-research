import CorrectBand
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol
namespace Barrier
variable {r y z t x l k K L a b : R} {w f g F : R → R}
namespace Trace
variable (p : Trace w L K r f g)
include p
theorem sandwich (hy : 0<y) (ht : 0<t) (zl : y+t≤L)
    (kp : 0<k) (sq : k^2=K*r) (a0 : a*(k*y)=1) (b0 : b*(t*k^2*y)=1)
    (gap : ∀ u, 0<u → u<y → w u=1) (band : ∀ u, y<u → u<y+t → w u=K) :
    1 ≤ (1+a+b)*(y*(-g 0)) ∧ (1+a)*(y*(-g 0)-y^2*r) ≤ 1 := by
  have hl : Inside L y := ⟨by grind,by grind⟩
  have q := p.inc (le_refl _) hl.1 hl.2
  have e := p.dec (le_refl _) hl.1 hl.2
  rw [p.origin] at e
  obtain ⟨i,j⟩ := p.interface hl.1 (show y≤y+t by grind) zl kp sq band
  have u : f (y+t) ≤ b*(y*(-g 0)) := by
    apply YLow.cancel (mul_pos ht (mul_pos kp kp))
    rw [show t*(k*k)*(b*(y*(-g 0)))=(b*(t*k^2*y))*(-g 0) by grind,b0]
    grind
  have v : f y ≤ a*(y*(-g 0))+f (y+t) := by
    apply YLow.cancel kp
    rw [show k*(a*(y*(-g 0))+f (y+t))=a*(k*y)*(-g 0)+k*f (y+t) by grind,a0]
    grind
  refine ⟨by grind,?_⟩
  have h := p.upper hl kp sq
  have l := mul_le_mul_of_nonneg_left (p.light hl gap) hl.1
  have w : a*(y*(-g 0)-y^2*r) ≤ f y := by
    apply YLow.cancel kp
    rw [show k*(a*(y*(-g 0)-y^2*r))=a*(k*y)*(-g 0-y*r) by grind,a0]
    have := p.light hl gap
    grind
  grind
end Trace

/-- Full and finite layers, any bounded background beyond the layer.
At positive rates choose a=1/(κ y), b=1/(t κ² y). -/
theorem layerBound {d : Segment w L K} (p : Solver d)
    (rp : 0≤r) (hy : 0<y) (ht : 0<t) (zl : y+t≤L)
    (kp : 0<k) (sq : k^2=K*r) (a0 : a*(k*y)=1) (b0 : b*(t*k^2*y)=1)
    (gap : ∀ u, 0<u → u<y → w u=1) (band : ∀ u, y<u → u<y+t → w u=K) :
    1 ≤ (1+a+b)*(y*(r*p.model.rho r)) ∧
      (1+a)*(y*(r*p.model.rho r)-y^2*r) ≤ 1 := by
  obtain ⟨g,h,i,j,l⟩ := p.traces rp
  have z : Trace w L K r (p.f r).val g := ⟨d,rp,h,i,j⟩
  rw [←l]
  exact z.sandwich hy ht zl kp sq a0 b0 gap band

theorem stepBound {d : Segment (layer y (y+t) K) L K} (p : Solver d)
    (rp : 0≤r) (hy : 0<y) (ht : 0<t) (zl : y+t≤L)
    (kp : 0<k) (sq : k^2=K*r) (a0 : a*(k*y)=1) (b0 : b*(t*k^2*y)=1) :
    1 ≤ (1+a+b)*(y*(r*p.model.rho r)) ∧
      (1+a)*(y*(r*p.model.rho r)-y^2*r) ≤ 1 := by
  apply layerBound p rp hy ht zl kp sq a0 b0
  all_goals intro u i j;unfold layer stepAt;split <;> split <;> grind
#print axioms stepBound
end Barrier
end Correct
