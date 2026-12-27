import HighBudget
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

variable {u m X Y b q : R}

theorem squeeze (d : b^2-a^2 = c^2) (p : 0 ≤ b) : a ≤ b := by
  have := sq_nonneg (a:=c)
  by_cases k : b < a
  · have := mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
    grind
  grind

/-- m = |z|, X+iY=z, u = |μ+z²|. -/
theorem angle (nn : 0 ≤ u)
    (p : 0 ≤ m) (sq : m^2 = X^2+Y^2)
    (eq : u^2 = (a+X^2-Y^2)^2+(2*X*Y)^2) : X*(a+m^2) ≤ m*u := by
  have d : (m*u)^2-(X*(a+m^2))^2 = (Y*(a-m^2))^2 := by
    simp only [Moments.pow_mul_base,eq,sq]
    grind
  exact squeeze d (mul_nonneg p nn)

theorem halfFactor (hx : 0 < X) (h : 0 < a) (nn : 0 ≤ u)
    (p : 0 ≤ m) (sq : m^2 = X^2+Y^2)
    (eq : u^2 = (a+X^2-Y^2)^2+(2*X*Y)^2)
    (hr : 0 < r) (rad : m^2 ≤ 9*r) :
    0 < u ∧ X^2*(a+r) ≤ 9*r*u := by
  have low : X ≤ m := by
    have := sq_nonneg (a:=Y)
    by_cases z : m < X
    · have := mul_pos (show 0 < X-m by grind) (show 0 < X+m by grind); grind
    grind
  have mp : 0 < m := by grind
  have y := angle nn p sq eq
  have v := mul_pos hx (show 0 < a+m^2 by have := sq_nonneg (a:=m); grind)
  have up : 0 < u := (mul_lt_mul_iff_of_pos_left mp).mp (by grind)
  have sm := mul_le_mul_of_nonneg_right low p
  have f := mul_le_mul_of_nonneg_right (show X*m ≤ 9*r by grind) (show 0 ≤ a by grind)
  have g := mul_le_mul_of_nonneg_right sm (show 0 ≤ r by grind)
  have k := mul_pos hr (mul_pos mp mp)
  have b := mul_le_mul_of_nonneg_left
    (show X*m*(a+r) ≤ 9*r*(a+m^2) by grind) (show 0 ≤ X by grind)
  have t := mul_le_mul_of_nonneg_left y (show 0 ≤ 9*r by grind)
  exact ⟨up,(mul_le_mul_iff_of_pos_left mp).mp (by grind)⟩

/-- Aggregate the single-pole comparison, using a real majorant f_i
    at z and spectral weight w_i = ρ_i(r). -/
theorem halfArm {μ w f g : Nat → R} (hx : 0 < X)
    (p : 0 ≤ m) (sq : m^2 = X^2+Y^2) (hr : 0 < r) (rad : m^2 ≤ 9*r)
    (h : Mixture r μ w x) (z : ∀ i, 0 ≤ g i ∧
      g i ^ 2 = (μ i+X^2-Y^2)^2+(2*X*Y)^2 ∧ f i*g i = (μ i+r)*w i)
    (e : Sum f A) :
    X^2*A ≤ 9*r*x.v := by
  have pos : 0 < X^2 := by have := mul_pos hx hx; grind
  apply mulSup e.2 pos
  intro n
  have cmp : ∀ i, X^2*f i ≤ 9*r*w i := by
    intro i
    obtain ⟨nu,eq,id⟩ := z i
    obtain ⟨a,b⟩ := halfFactor hx (h.pole i) nu p sq eq hr rad
    apply (mul_le_mul_iff_of_pos_right a).mp
    rw [Semiring.mul_assoc (X^2) (f i) (g i),id]
    have := mul_le_mul_of_nonneg_right b (h.mass i)
    grind
  rw [←Count.sum_scale]
  have t := Count.sum_mono (n:=n) (x:=fun i => X^2*f i) (y:=fun i => 9*r*w i)
    (fun i _ => cmp i)
  rw [Count.sum_scale w] at t
  exact le_trans t (mul_le_mul_of_nonneg_left (h.val.1 n) (by grind))

#print axioms halfArm

end High
