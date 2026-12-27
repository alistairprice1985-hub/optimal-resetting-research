import CoexistTransition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {Y : R} {f g : R → R → R}

/-- Joint continuity on [0,Y] × [0,∞), including its two axes. -/
def Cont (Y : R) (f : R → R → R) :=
  ∀ y r, Inside Y y → 0 ≤ r → ∀ e, 0 < e →
    ∃ d, 0 < d ∧ ∀ z s, Inside Y z → 0 ≤ s →
      y-d < z → z < y+d → r-d < s → s < r+d →
      f y r-e < f z s ∧ f z s < f y r+e

theorem Cont.const (v : R) : Cont Y (fun _ _ => v) := by
  intro y r _ _ e h
  refine ⟨e,h,?_⟩; intros; grind

theorem Cont.rate : Cont Y (fun _ r => r) := by
  intro y r _ _ e h
  exact ⟨e,h,fun _ _ _ _ _ _ a b => ⟨a,b⟩⟩

theorem Cont.combine (u : Cont Y f) (v : Cont Y g) (h : R → R → R)
    (small : ∀ x y e : R, 0 < e → ∃ d, 0 < d ∧ ∀ a b,
      x-d < a → a < x+d → y-d < b → b < y+d →
      h x y-e < h a b ∧ h a b < h x y+e) :
    Cont Y (fun y r => h (f y r) (g y r)) := by
  intro y r hy hr e ep
  obtain ⟨k,kp,w⟩ := small (f y r) (g y r) e ep
  obtain ⟨d,dp,a⟩ := u y r hy hr k kp
  obtain ⟨l,lp,b⟩ := v y r hy hr k kp
  obtain ⟨i,ip,id,il⟩ := smaller dp lp
  refine ⟨i,ip,?_⟩
  intro z s hz hs p q t m
  obtain ⟨u1,u2⟩ := a z s hz hs (by grind) (by grind) (by grind) (by grind)
  obtain ⟨v1,v2⟩ := b z s hz hs (by grind) (by grind) (by grind) (by grind)
  exact w _ _ u1 u2 v1 v2

theorem Cont.add (u : Cont Y f) (v : Cont Y g) :
    Cont Y (fun y r => f y r + g y r) := by
  apply u.combine v (· + ·)
  intro x y e ep
  obtain ⟨d,dp,de,_⟩ := smaller ep ep
  obtain ⟨l,lp,ld,le⟩ := smaller dp (show 0 < e-d by grind)
  refine ⟨l,lp,?_⟩
  intros; grind

theorem rectangle {x y B d : R} (_b : 0 < B) (p : 0 < d)
    (x1 : -B < x) (x2 : x < B) (y1 : -d < y) (y2 : y < d) :
    -(d*B) < x*y ∧ x*y < d*B := by
  by_cases h : 0 ≤ x
  · have := mul_le_mul_of_nonneg_right (le_of_lt y1) h
    have := mul_le_mul_of_nonneg_right (le_of_lt y2) h
    have := mul_lt_mul_of_pos_left x2 p
    grind
  · have := mul_le_mul_of_nonpos_right (le_of_lt y1) (show x ≤ 0 by grind)
    have := mul_le_mul_of_nonpos_right (le_of_lt y2) (show x ≤ 0 by grind)
    have := mul_lt_mul_of_pos_left x1 p
    grind

theorem Cont.mul (u : Cont Y f) (v : Cont Y g) :
    Cont Y (fun y r => f y r * g y r) := by
  apply u.combine v (· * ·)
  intro x y e ep
  let B := x^2+y^2+3
  have x1 := sq_nonneg (a:=x+1)
  have x2 := sq_nonneg (a:=x-1)
  have y1 := sq_nonneg (a:=y+1)
  have y2 := sq_nonneg (a:=y-1)
  have xx := sq_nonneg (a:=x)
  have yy := sq_nonneg (a:=y)
  have b : 0 < B := by unfold B; grind
  have t : 0 < 2*B := by grind
  obtain ⟨d,dp,ld,sd⟩ := smaller zero_lt_one (mul_pos ep (inv_pos_iff.mpr t))
  have db := (lt_mul_inv_iff_mul_lt _ _ t).mp sd
  refine ⟨d,dp,?_⟩
  intro a c p q l w
  have u := rectangle (x:=x) (y:=c-y) b dp (by unfold B; grind) (by unfold B; grind)
    (by grind) (by grind)
  have v := rectangle (x:=c) (y:=a-x) b dp (by unfold B; grind) (by unfold B; grind)
    (by grind) (by grind)
  grind

theorem Cont.stable (u : Cont Y f) (L : R) : Stable Y L f := by
  intro y r hy hr ne
  by_cases p : 0 < f y r
  · obtain ⟨d,dp,w⟩ := u y r hy hr.1 _ p
    refine ⟨d,dp,?_⟩
    intro z s hz hs i j k l
    have := w z s hz hs.1 i j k l
    grind
  obtain ⟨d,dp,w⟩ := u y r hy hr.1 _ (show 0 < -f y r by grind)
  refine ⟨d,dp,?_⟩
  intro z s hz hs i j k l
  have := w z s hz hs.1 i j k l
  grind
#print axioms Cont.mul
end Coexist
