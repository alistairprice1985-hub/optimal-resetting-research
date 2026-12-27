import CorrectGrowth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
variable {A δ : R}

theorem pos4 (p : 0 < e) : 0 < e^4 := by
  have i := mul_pos p p
  have := mul_pos i i
  grind

theorem bound4 (p : 0 < e) (q : 0 < δ) (v : t*δ ≤ e) (tp : 0 < t) (eq : b=t*t) :
    δ^4*b^2 ≤ e^4 := by
  have h := mul_pos tp q
  have := mul_nonneg (show 0 ≤ e-t*δ by grind) (show 0 ≤ e+t*δ by grind)
  have := mul_nonneg (show 0 ≤ e^2-(t*δ)^2 by grind)
    (show 0 ≤ e^2+(t*δ)^2 by have := sq_nonneg (a:=t*δ); have := sq_nonneg (a:=e); grind)
  rw [eq]; grind

theorem convert (e K A W : R) (eq : K*e^8=1) :
    2112*(A*e^2)*K^2*(e^5*W)^3 = 2112*A*e*W^3 := by
  rw [show 2112*(A*e^2)*K^2*(e^5*W)^3 = 2112*A*e*W^3*(K*e^8)^2 by grind,eq]
  grind

theorem extract (ep : 0 < e) (eq : K*e^8=1) (j : 0 < δ)
    (a : 0 ≤ A) (v : 0 ≤ B) (l : δ^4*b^2 ≤ e^4)
    (ob : 1 ≤ 2112*(A*e^2)*K^2*(e^5*B+A*e^2*b^2)^3) :
    (δ^4)^3 ≤ 2112*A*e*(δ^4*B+A*e)^3 := by
  have p := pos4 j
  have k := mul_nonneg a (sq_nonneg (a:=e))
  have e5 : 0 < e^5 := by have := mul_pos ep (pos4 ep); grind
  have f := mul_nonneg (le_of_lt e5) v
  have g := mul_nonneg k (sq_nonneg (a:=b))
  have s := mul_le_mul_of_nonneg_left l k
  have h := cubeMonotone (mul_nonneg (le_of_lt p)
    (show 0 ≤ e^5*B+A*e^2*b^2 by grind))
    (show δ^4*(e^5*B+A*e^2*b^2) ≤ e^5*(δ^4*B+A*e) by grind)
  have t := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2112*(A*e^2)*K^2 by have := mul_nonneg k (sq_nonneg (a:=K)); grind)
  rw [convert _ _ _ _ eq] at t
  have := mul_le_mul_of_nonneg_left ob
    (show 0 ≤ (δ^4)^3 by have := mul_pos p (mul_pos p p); grind)
  grind
#print axioms extract
end Correct
