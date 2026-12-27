import CorrectQ
import CorrectResolved
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open GreenArm
namespace Resolved
variable (f : Resolved R)
theorem ep4 : 0<f.e^4 := by
  have t := mul_pos f.ep f.ep
  have := mul_pos t t
  grind

theorem massRange : 0 < f.ell ∧ f.ell ≤ f.scaled := by
  rw [f.mass]
  refine ⟨mul_pos f.ep4 (mp f.sol),?_⟩
  have j := mul_le_mul_of_nonneg_left f.seg.massBounds.2 (le_of_lt f.ep4)
  conv at j => rhs; rw [f.length]
  rw [f.sol.atZero]
  have t : f.e^4*(f.e^4*f.scaled*f.K)=f.scaled := by
    rw [show f.e^4*(f.e^4*f.scaled*f.K)=(f.K*f.e^8)*f.scaled by grind,f.contrast];grind
  rwa [t] at j

theorem norm : f.L=f.scaled*f.ell := by
  rw [f.size,f.mass,f.sol.atZero]
  change f.len*f.seg.mass=_
  conv => lhs; lhs; rw [f.length]
  grind

theorem momentBound :
    24*f.p+(4*f.ell-3*f.scaled)^2 ≤ 9*f.scaled^2 := by
  obtain ⟨_,_,a,b⟩ := f.sol.geometry
  have j := Geo.upper f.seg.complete a b
  have q := mp f.sol
  have t : f.sol.model.loss 0=f.p*f.sol.model.mass := by
    rw [f.moment,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  rw [t] at j
  conv at j => rhs; lhs; rhs; rw [f.length]
  have h := mul_le_mul_of_nonneg_left j (le_of_lt (mul_pos f.ep4 f.ep4))
  rw [show f.e^4*f.e^4=f.e^8 by grind,
    show f.e^8*(3*f.K*(f.p*f.sol.model.mass))=(f.K*f.e^8)*(3*f.p*f.sol.model.mass) by grind,
    show f.e^8*(3*f.K*f.sol.model.mass^2*(f.e^4*f.scaled)-2*f.sol.model.mass^3)=
      (f.K*f.e^8)*(3*f.sol.model.mass^2*(f.e^4*f.scaled))-2*f.e^8*f.sol.model.mass^3 by grind,
    f.contrast] at h
  rw [f.mass]
  apply YLow.cancel q
  grind

theorem varianceBound : f.ell^4 ≤ 45*(f.q-f.p^2) := by
  have u := qLower f.sol f.moment.symm f.second.symm
  have e := mul_le_mul_of_nonneg_left u (sq_nonneg (a:=f.e^8))
  rw [show (f.e^8)^2*(45*f.K^2*(f.q-f.p^2))=45*(f.K*f.e^8)^2*(f.q-f.p^2) by grind,
      f.contrast] at e
  rw [f.mass]
  grind

theorem qBound : 0 ≤ f.q ∧ f.q ≤ f.L^2 := by
  refine ⟨?_,by rw [f.second,f.size];exact qUpper f.sol⟩
  have := f.varianceBound
  have := sq_nonneg (a:=f.p)
  have := sq_nonneg (a:=f.ell^2)
  grind
#print axioms varianceBound
#print axioms momentBound
end Resolved
end Correct
