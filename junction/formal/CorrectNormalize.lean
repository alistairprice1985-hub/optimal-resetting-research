import CorrectObstacle
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D x F Q E τ : R}

def left (x u : R) := x*(1-u*x)*(1-2*(u*x)^2)
def right (H D g z v B C e x : R) :=
  v*(x^2*(peak H D g z v+C*e^2*(x^2)^2+D*v*e*x^2)+B)

theorem simplifySecant (ep : 0 < e) (vp : 0 < v)
    (diff : F ≤ e*H*(e*z)-g*(e*z)^2+C*(e*x*(e*x))^2)
    (step : (e*z-e*x*(e*x))*D ≤ Q)
    (j : e^4*(e*x)*(1-u*x)*(1-2*(u*x)^2) ≤
      e*v*(e*x*(e*x)*F+e^4*B-e*v*(e*x*(e*x))*Q)) :
    left x u ≤ right H D g z v B C e x := by
  have xp := sq_nonneg (a:=e*x)
  have yp := mul_pos ep vp
  have a := mul_le_mul_of_nonneg_left diff (mul_nonneg (le_of_lt yp) xp)
  have i := mul_le_mul_of_nonneg_left step (mul_nonneg (le_of_lt (mul_pos yp yp)) xp)
  have p := mul_pos ep ep
  have h : 0 < e^5 := by have := mul_pos (mul_pos p p) ep; grind
  apply (mul_le_mul_iff_of_pos_left h).mp
  unfold left right peak
  grind

def cost (H D g z v B e u τ : R) :=
  3*(v*B)*(z*v*(peak H D g z v+2*B*u^2)+e*τ⁻¹*(v*B))

theorem simplifyOrigin (ep : 0 < e) (vp : 0 < v) (bp : 0 < B) (zp : 0 < z)
    (diff : F ≤ e*H*(e*z)-g*(e*z)^2)
    (step : e*z*D ≤ Q) (slope : e^2*E ≤ 2*u^2)
    (j : e*z*(1-τ) ≤ 3*K*(e^5*(v*B))*
       (e*z*(e*v)*(F+e^4*B*E-e*v*Q)+τ⁻¹*(e^5*(v*B))))
    (eq : K*e^8=1) :
    z*(1-τ) ≤ cost H D g z v B e u τ := by
  have p := mul_pos ep ep
  have ye := mul_pos ep vp
  have k := mul_pos (mul_pos ep zp) ye
  have h := mul_le_mul_of_nonneg_left diff (le_of_lt k)
  have i := mul_le_mul_of_nonneg_left step (le_of_lt (mul_pos k ye))
  have c := mul_le_mul_of_nonneg_left slope (le_of_lt (mul_pos k (mul_pos p bp)))
  let W := z*v*(peak H D g z v+2*B*u^2)+e*τ⁻¹*(v*B)
  have bnd : e*z*(e*v)*(F+e^4*B*E-e*v*Q)+τ⁻¹*(e^5*(v*B)) ≤ e^4*W := by
    unfold W peak
    grind
  have kp : 0 < K := by
    have g := mul_pos p p
    have l : 0 < e^8 := by have := mul_pos g g; grind
    apply (mul_lt_mul_iff_of_pos_right l).mp
    rw [eq]; grind
  have a := mul_pos (mul_pos (mul_pos p p) ep) (mul_pos vp bp)
  have l := mul_le_mul_of_nonneg_left bnd (show 0 ≤ 3*K*(e^5*(v*B)) by
    have := mul_pos kp a; grind)
  have b : 3*K*(e^5*(v*B))*(e^4*W)=e*cost H D g z v B e u τ := by
    rw [show 3*K*(e^5*(v*B))*(e^4*W)=e*(K*e^8)*(3*(v*B)*W) by grind,eq]
    unfold cost W; grind
  apply (mul_le_mul_iff_of_pos_left ep).mp
  rw [←b]
  exact le_trans (by rw [←Semiring.mul_assoc]; exact j) l

#print axioms simplifySecant
#print axioms simplifyOrigin
end Correct
