import PositionCapSides

noncomputable section
namespace RealRestart.Spacing.PositionBase
open Optical.Taper Arbor Prism.JunctionLink PositionCap
variable {K L₁ L₂ b c d e x y z t u q ε E D T A B₁ B₂ a₁ a₂ : ℝ} {n k p m j N : ℕ}
variable {w v w₂:ℝ→ℝ}
set_option maxHeartbeats 1600000

structure Room (K b c X Y T a₁ a₂:ℝ) : Prop where
  left : 0<a₁
  right : 0<a₂
  ux : 4*a₁≤b*c
  uy : 4*a₂≤b*c
  lx : 4*a₁≤X
  ly : 4*a₂≤Y
  mx : 10^6*T≤K*a₁^2
  my : 10^6*T≤K*a₂^2
  cost : 10^6*T*b≤K*a₁*a₂^2 ∨ 10^6*T*b≤K*a₂*a₁^2

theorem Room.swap (g:Room K b c L₁ L₂ T a₁ a₂) : Room K b c L₂ L₁ T a₂ a₁ :=
  ⟨g.right,g.left,g.uy,g.ux,g.ly,g.lx,g.my,g.mx,g.cost.symm⟩

theorem arrange (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (dp:0<D) (ep:0<E)
    (de:E^2≤D) (ed:D≤E) (d1:D≤1) (dl:b*D≤L₁) (er:b*E≤L₂) :
    Room K b c L₁ L₂ (K*b^2*c^3*D*E^2/10^10) (b*c*D/4) (b*c*E/4) := by
  have c1 : c≤1:=by linarith
  have e1 : E≤1:=by nlinarith
  have ka : 0<K:=zero_lt_one.trans_le kp
  have up (z:ℝ) (h:z≤1) : 4*(b*c*z/4)≤b*c:=by
    linarith [mul_le_of_le_one_right (mul_pos bp cp).le h]
  have ar (z u:ℝ) (p:0<z) (h:b*z≤u) : 4*(b*c*z/4)≤u:=by
    linarith [mul_le_of_le_one_right (mul_pos bp p).le c1]
  have tl : 10^6*(K*b^2*c^3*D*E^2/10^10)≤K*(b*c*D/4)^2:=by
    have h : c*E^2≤D:=(mul_le_of_le_one_left (sq_nonneg E) c1).trans de
    have hh := mul_le_mul_of_nonneg_left h (show 0≤K*b^2*c^2*D by positivity)
    linarith [show 0≤K*b^2*c^2*D^2 by positivity]
  refine ⟨by positivity,by positivity,up _ d1,up _ e1,ar _ _ dp dl,ar _ _ ep er,
    tl,tl.trans ?_,.inl ?_⟩
  · have s:=mul_le_mul_of_nonneg_left ed (mul_pos bp cp).le
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) ka.le
  · linarith [show 0≤K*b^3*c^3*D*E^2 by positivity]

theorem room (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1) (l:0<L₁) (r:0<L₂) :
    ∃ T a₁ a₂, Room K b c L₁ L₂ T a₁ a₂ ∧
      T*c^2*10^10=budget K b c L₁ L₂ := by
  let D:=shortSide b L₁ L₂
  let E:=longSide b L₁ L₂
  have dp:0<D:=shortSide_pos bp l r
  have ep:0<E:=longSide_pos bp l r
  have sq:E^2≤D:=(pow_le_pow_left₀ ep.le (min_le_left _ _) 2).trans_eq (Real.sq_sqrt dp.le)
  have d₁:D≤1:=min_le_left _ _
  have dl:b*D≤min L₁ L₂:=by rw [mul_comm];exact (le_div_iff₀ bp).mp (min_le_right _ _)
  have er:b*E≤max L₁ L₂:=by rw [mul_comm];exact (le_div_iff₀ bp).mp (min_le_right _ _)
  have ed:D≤E := le_min (by
    have :=Real.sq_sqrt dp.le
    nlinarith [Real.sqrt_nonneg D]) ((le_div_iff₀ bp).mpr (by
      rw [mul_comm];exact dl.trans ((min_le_left _ _).trans (le_max_left _ _))))
  have g:=arrange kp bp cp unit dp ep sq ed d₁ dl er
  refine ⟨K*b^2*c^3*D*E^2/10^10,?_⟩
  have t:K*b^2*c^3*D*E^2/10^10*c^2*10^10=budget K b c L₁ L₂:=by
    unfold PositionCap.budget E D
    ring
  rcases le_total L₁ L₂ with h|h
  · rw [min_eq_left h,max_eq_right h] at g
    exact ⟨_,_,g,t⟩
  rw [min_eq_right h,max_eq_left h] at g
  exact ⟨_,_,g.swap,t⟩
#print axioms room

end RealRestart.Spacing.PositionBase
