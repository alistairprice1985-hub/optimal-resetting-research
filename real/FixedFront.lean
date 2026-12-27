import FixedPositionLaw

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

namespace Junction
open Arbor Prism.JunctionLink Short.RI Short.Vol
variable {b c d e a z X Y q : ℝ} {m n : ℕ}
set_option maxHeartbeats 1600000

/-- Budget when the distance from the reset point to the junction may tend to zero. -/
def front (K b L₁ L₂ : ℝ) := K*min ((min L₁ L₂)^2) (joint L₁ L₂/b)

theorem frontScales (K c:ℝ) (bp:0<b) (l:0<L₁) (r:0<L₂) (sm:min L₁ L₂≤b) :
    ∃ X Y:ℝ,0<X ∧ X≤1 ∧ b*X≤min L₁ L₂ ∧ b*Y≤max L₁ L₂ ∧ X≤Y ∧ Y^2≤X ∧
      c^2*front K b L₁ L₂ = K*(b*c)^2*X*Y^2:=by
  let L:=min L₁ L₂
  let U:=max L₁ L₂
  let X:=L/b
  have lp:0<L:=lt_min l r
  have xp:0<X:=div_pos lp bp
  have x1:X≤1:=(div_le_one bp).mpr sm
  have bx:b*X=L:=by unfold X;field_simp
  have xu:X≤U/b:=div_le_div_of_nonneg_right
    ((min_le_left L₁ L₂).trans (le_max_left _ _)) bp.le
  have sq:=Real.sq_sqrt xp.le
  have root:X≤Real.sqrt X:=by nlinarith [Real.sqrt_nonneg X]
  unfold front
  rw [jointEq]
  change ∃ X Y:ℝ,0<X ∧ X≤1 ∧ b*X≤L ∧ b*Y≤U ∧ X≤Y ∧ Y^2≤X ∧
    c^2*(K*min (L^2) (L*U^2/b)) = K*(b*c)^2*X*Y^2
  have bu:b*(U/b)=U:=by field_simp
  have p:L*U^2/b=L*b*(U/b)^2:=by field_simp
  have z:L^2=L*b*X:=by rw [mul_assoc,bx,pow_two]
  have f:0<L*b:=mul_pos lp bp
  rcases le_total (U/b) (Real.sqrt X) with i|i
  · have j:=(pow_le_pow_left₀ (xp.le.trans xu) i 2).trans_eq sq
    refine ⟨X,U/b,xp,x1,bx.le,bu.le,xu,j,?_⟩
    rw [min_eq_right (show L*U^2/b≤L^2 by rw [p,z];exact mul_le_mul_of_nonneg_left j f.le),p]
    rw [←bx]
    ring
  have j:=pow_le_pow_left₀ (Real.sqrt_nonneg X) i 2
  rw [sq] at j
  have w:=(mul_le_mul_of_nonneg_left i bp.le).trans_eq bu
  refine ⟨X,Real.sqrt X,xp,x1,bx.le,w,root,sq.le,?_⟩
  rw [min_eq_left (show L^2≤L*U^2/b by rw [p,z];exact mul_le_mul_of_nonneg_left j f.le),sq]
  rw [←bx]
  ring

#print axioms frontScales

end Junction
end RealRestart
