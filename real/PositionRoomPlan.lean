import PositionRoom
import PositionLarge

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

theorem Room.plan (g:Room K b c L₁ L₂ T a₁ a₂) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (tp:2≤T): ∃ B₁ B₂ A, Position.Plan b c L₁ L₂ K T a₁ a₂ B₁ B₂ A:=by
  have l:=g.left
  have r:=g.right
  have w:b*c≤1:=(mul_le_of_le_one_right bp.le (by linarith)).trans (by linarith)
  have bx (a:ℝ) (p:0<a) (s:4*a≤b*c) (u:10^6*T≤K*a^2):
      1≤T/a^2 ∧ T/a^2≤K ∧ T/a^2*a^2=T:=by
    have t:a≤1:=by linarith
    exact ⟨(one_le_div (by positivity)).mpr (by nlinarith),
      (div_le_iff₀ (by positivity)).mpr (by linarith),div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨b₁,l₁,t₁⟩:=bx _ l g.ux g.mx
  obtain ⟨b₂,l₂,t₂⟩:=bx _ r g.uy g.my
  refine ⟨_,_,b*c*T/(a₁*a₂),bp,cp,unit,l,r,g.lx,g.ly,
    by linarith [g.ux],by linarith [g.uy],b₁,b₂,l₁,l₂,t₁,t₂,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by positivity)]
  have z : T*b≤10^6*T*b:=mul_le_mul_of_nonneg_right (by linarith) bp.le
  rcases g.cost with h|h
  · exact Or.inr ((div_le_iff₀ (by positivity)).mpr
      (by linarith [mul_le_mul_of_nonneg_left (z.trans h) cp.le]))
  exact Or.inl ((div_le_iff₀ (by positivity)).mpr
    (by linarith [mul_le_mul_of_nonneg_left (z.trans h) cp.le]))

theorem floors (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂)
    (t₂:2≤t) (cost:10^10*t≤PositionCap.budget K b c L₁ L₂) :
    ∃ T a₁ a₂,Room K b c L₁ L₂ T a₁ a₂ ∧ t≤T*c^2 ∧ t≤T:=by
  obtain ⟨T,a₁,a₂,g,s⟩:=room kp bp cp unit l r
  rw [←s] at cost
  have u:t≤T*c^2:=by linarith
  have tp:0<T:=pos_of_mul_pos_left (by linarith : 0<T*c^2) (sq_nonneg _)
  exact ⟨_,_,_,g,u,u.trans (mul_le_of_le_one_right tp.le
    (by nlinarith [show c≤1 by linarith]))⟩
#print axioms floors
#print axioms Room.plan

end RealRestart.Spacing.PositionBase
