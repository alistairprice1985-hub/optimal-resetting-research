import FixedTally

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

/-- When the longer arm is sufficiently long it can be truncated at the
square root of the shorter scale for the budget calculation. -/
theorem effective (kp:1≤K) (zp:0<z) (zs:z≤1) (l:0<L₁) (r:0<L₂)
    (sm:min L₁ L₂≤2) :
    ∃ X Y:ℝ,0<X ∧ X≤1 ∧ X≤min L₁ L₂ ∧ Y≤max L₁ L₂ ∧ X≤Y ∧ Y^2≤X ∧
      need K L₁ L₂ z ≤4*(K*z^2*X*Y^2):=by
  let X:=min 1 (min L₁ L₂)
  let U:=max L₁ L₂
  have xp:0<X:=lt_min zero_lt_one (lt_min l r)
  have x1:X≤1:=min_le_left _ _
  have xl:X≤min L₁ L₂:=min_le_right _ _
  have xu:X≤U:=xl.trans ((min_le_left _ _).trans (le_max_left _ _))
  have size:min L₁ L₂≤2*X:=by
    unfold X
    rcases le_total (1:ℝ) (min L₁ L₂) with h|h
    · rw [min_eq_left h];linarith
    rw [min_eq_right h];linarith [lt_min l r]
  have p:0<K:=by linarith
  have f:0<K*z^2:=by positivity
  have sq:=Real.sq_sqrt xp.le
  have root:X≤Real.sqrt X:=by nlinarith [Real.sqrt_nonneg X]
  rcases le_total U (Real.sqrt X) with i|i
  · refine ⟨X,U,xp,x1,xl,le_rfl,xu,(pow_le_pow_left₀ (xp.le.trans xu) i 2).trans_eq sq,?_⟩
    apply (useJoint kp zp zs l r).trans
    rw [jointEq]
    have h:=mul_le_mul_of_nonneg_right (show min L₁ L₂≤4*X by linarith) (sq_nonneg U)
    change K*z^2*(min L₁ L₂*U^2)≤_
    linarith [mul_le_mul_of_nonneg_left h f.le]
  refine ⟨X,Real.sqrt X,xp,x1,xl,i,root,sq.le,?_⟩
  apply (useLog kp zp zs).trans
  rw [sq]
  have h:=simpleLog kp l r
  have u:=pow_le_pow_left₀ h.1 (h.2.2.trans size) 2
  linarith [mul_le_mul_of_nonneg_left u f.le]

#print axioms effective

end Junction
end RealRestart
