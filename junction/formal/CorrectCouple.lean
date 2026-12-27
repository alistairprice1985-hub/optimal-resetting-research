import CorrectInput
import CorrectTip
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI
namespace Barrier
variable {r x y v t d e K a : R}
theorem dimension (ep : 0<e) (xp : 0<x) (i : x^2*r=e^2) (ke : K*e^8=1)
    (dy : d*(v*t)=e^3) (vp : 0<v) :
    ∃ k : R, 0<k ∧ k^2=K*r ∧ (e^2*(v⁻¹*x))*(k*(v*e))=1 ∧
      (e^2*(d*x^2))*(t*k^2*(v*e))=1 := by
  have u := mul_pos (mul_pos (mul_pos ep ep) ep) xp
  obtain ⟨k,l⟩ := divide (show 0<e^3*x by grind) 1
  have p : 0<k := (mul_lt_mul_iff_of_pos_left (show 0<e^3*x by grind)).mp (by grind)
  have z := Field.inv_mul_cancel (a:=v) (by grind)
  have s : k^2=K*r := by
    have h : 0<(e^3*x)^2 := by have := mul_pos u u;grind
    have j : (e^3*x)^2*k^2=1 := by rw [show (e^3*x)^2*k^2=(e^3*x*k)^2 by grind,l];grind
    have o : (e^3*x)^2*(K*r)=1 := by
      rw [show (e^3*x)^2*(K*r)=K*e^6*(x^2*r) by grind,i,
        show K*e^6*e^2=K*e^8 by grind,ke]
    exact le_antisymm (YLow.cancel h (by grind)) (YLow.cancel h (by grind))
  exact ⟨k,p,s,by rw [show e^2*(v⁻¹*x)*(k*(v*e))=v⁻¹*v*(e^3*x*k) by grind,l,z];grind,
    by rw [show e^2*(d*x^2)*(t*k^2*(v*e))=d*(v*t)*(e^3*x^2*k^2) by grind,dy,
      show e^3*(e^3*x^2*k^2)=(e^3*x*k)^2 by grind,l];grind⟩

theorem scaled {L : R} {s : Segment (layer (v*e) (v*e+t) K) L K} (n : Solver s)
    (ep : 0<e) (xp : 0<x) (rp : 0<r) (i : x^2*r=e^2) (ke : K*e^8=1)
    (dy : d*(v*t)=e^3) (vp : 0<v) (tp : 0<t) (fits : v*e+t≤L) (h : R)
    (eq : v*e*(r*n.model.rho r)=1+e^2*h) :
    1≤(1+e^2*(v⁻¹*x+d*x^2))*(1+e^2*h) ∧
    (1+e^2*(v⁻¹*x))*((1+e^2*h)-e^2*(v^2*r))≤1 := by
  obtain ⟨k,p,j,m,u⟩ := dimension ep xp i ke dy vp
  have z := stepBound n (le_of_lt rp) (mul_pos vp ep) tp fits p j m u
  rw [eq] at z
  grind
#print axioms scaled
end Barrier
end Correct
