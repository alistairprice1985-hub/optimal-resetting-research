import HorizonFocus
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable {L E : R} {w₀ w₁ w₂ : R → R}
variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}
variable [Euclidean R] {f : Map R} {q : Model R}

theorem optimize (hc : CompleteUnit R) (hz : 0<Z) (hl : 0≤L) :
    ∃ x t,0<x ∧ x^2=1+L*Z ∧ 0<t ∧ 4*t≤Z ∧ 4*t*x=Z ∧ 16*t^2*L≤Z := by
  have n := mul_nonneg hl (le_of_lt hz)
  obtain ⟨x,p,u⟩ := positiveRoot hc (show 0<1+L*Z by grind)
  have a : 1≤x := sq_le (le_of_lt p) (by grind)
  let t := Z*(4*x)⁻¹
  have b := mul_pos hz (inv_pos_iff.mpr (show 0<4*x by grind))
  have h : t*(4*x)=Z := by
    unfold t; rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind)]; grind
  have c := mul_le_mul_of_nonneg_left a (show 0≤t from le_of_lt b)
  refine ⟨x,t,p,u,b,by grind,by grind,?_⟩
  have e : (t*(4*x))^2=Z^2 := by rw [h]
  have j := mul_le_mul_of_nonneg_left (show L*Z≤x^2 by grind)
    (sq_nonneg (a:=t))
  apply (mul_le_mul_iff_of_pos_right hz).mp
  calc
    _ = 16*(t^2*(L*Z)) := by grind
    _ ≤ 16*(t^2*x^2) := mul_le_mul_of_nonneg_left j (by grind)
    _ = (t*(4*x))^2 := by grind
    _ = Z*Z := by rw [e]; grind

theorem balance (hc : CompleteUnit R) (hz : 0<Z) (hl : 0≤L) (scale : Z^2≤384*K)
    (ha : 0≤A)
    (cost : ∀ t, 0<t → 4*t≤Z → ∃ N : Nat,
      (n:R)*t≤A*(Z+t*(N:R)) ∧ (N:R)≤1+10*t*L) :
    (n:R)^4≤4000000*A^4*(1+K*L^2) := by
  obtain ⟨x,t,p,u,b,w,h,g⟩ := optimize hc hz hl
  obtain ⟨N,q,e⟩ := cost t b w
  have c := mul_le_mul_of_nonneg_left e (le_of_lt b)
  have j := mul_le_mul_of_nonneg_left (show Z+t*(N:R)≤2*Z by grind) ha
  have v : (n:R)≤8*A*x := by
    apply (mul_le_mul_iff_of_pos_right b).mp
    rw [show 8*A*x*t=A*(2*Z) by rw [←h]; grind]
    exact le_trans q j
  have y := powWeak (cast_nn (R:=R) n) v 4
  have z := sq_nonneg (a:=1-L*Z)
  have k := mul_le_mul_of_nonneg_right scale (sq_nonneg (a:=L))
  have l : x^4≤2+768*K*L^2 := by
    rw [show x^4=(x^2)^2 by grind,u]
    grind
  have d : 0≤K*L^2 := mul_nonneg (by have := square hz; grind) (sq_nonneg (a:=L))
  have := mul_le_mul_of_nonneg_left l (High.pow_nn ha 4)
  have := mul_nonneg (High.pow_nn ha 4) d
  have := High.pow_nn ha 4
  grind

end Horizon
end Prism
