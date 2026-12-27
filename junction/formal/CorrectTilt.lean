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
structure Tilt (T : R → Jet R) (b p D : R) : Prop where
  pp : 0 ≤ p
  dp : 0 ≤ D
  small : 2*p*b ≤ 1
  steep : ∀ r, 0 ≤ r → r ≤ b → D ≤ (T r).d
  curve : ∀ r, 0 ≤ r → r ≤ b → -p*(T r).d ≤ (T r).dd

namespace Picture
variable (m : Picture J Z T G Y a b y B)
include m

theorem yConvex (hc : CompleteUnit R) (l : 0 < s) (u : s < b) :
    b*((Y s).v-1) ≤ s*((Y b).v-1) ∧ b*(Y 0).d ≤ (Y b).v-1 := by
  obtain ⟨x,h,k,q⟩ := chord hc m.yc.diff (le_refl _) l
  obtain ⟨t,i,j,w⟩ := chord hc m.yc.diff (le_of_lt l) u
  have mono (r z : R) (e : 0 ≤ r) (o : r ≤ z) (v : z ≤ b) : (Y r).d ≤ (Y z).d :=
    monotone hc m.yc.twice e o (fun n a d => m.ydd _ (le_trans e (le_of_lt a)) (le_trans (le_of_lt d) v))
  have := mul_le_mul_of_nonneg_left (mono x t (by grind) (by grind) (by grind))
    (mul_nonneg (le_of_lt l) (show 0 ≤ b-s by grind))
  have := mul_le_mul_of_nonneg_left (mono 0 x (by grind) (by grind) (by grind)) (le_of_lt l)
  have := mul_le_mul_of_nonneg_left (mono 0 t (by grind) (by grind) (by grind)) (show 0 ≤ b-s by grind)
  have := m.y0
  have := congrArg (b * ·) q
  have := congrArg (s * ·) q
  have := congrArg (s * ·) w
  grind

theorem tInc (hc : CompleteUnit R) (q : Tilt T b p D) (l : 0 ≤ r) (i : r ≤ s) (u : s ≤ b) :
    (s-r)*D ≤ (T s).v-(T r).v ∧ (T r).v ≤ (T s).v := by
  by_cases h : r=s
  · subst s; grind
  obtain ⟨x,v,w,k⟩ := chord hc m.tc.diff l (show r<s by grind)
  have := mul_le_mul_of_nonneg_left (q.steep x (by grind) (by grind)) (show 0 ≤ s-r by grind)
  have := mul_nonneg (show 0 ≤ s-r by grind) q.dp
  grind

theorem tComp (hc : CompleteUnit R) (q : Tilt T b p D)
    (l : 0 ≤ r) (i : r ≤ s) (u : s ≤ b) : (T r).d ≤ 2*(T s).d := by
  have k := ((Short.D.const 1).add ((Short.D.const (2*p)).mul Short.D.id)).mul m.tc.twice
  have h := monotone hc k l i (by
    intro x a b₀
    have x₀ : 0 ≤ x := by grind
    have x₁ : x ≤ b := by grind
    have y := le_trans q.dp (q.steep x x₀ x₁)
    have : 0 ≤ p*x := mul_nonneg q.pp x₀
    have := mul_le_mul_of_nonneg_left x₁ q.pp
    have := q.small
    have := mul_le_mul_of_nonneg_left (q.curve x x₀ x₁) (show 0 ≤ 1+2*p*x by grind)
    have := mul_nonneg (show 0 ≤ 1-2*p*x by grind) (mul_nonneg q.pp y)
    grind)
  have := mul_le_mul_of_nonneg_left u q.pp
  have := q.small
  have := mul_nonneg (mul_nonneg q.pp l) (le_trans q.dp (q.steep r l (le_trans i u)))
  have := mul_nonneg (show 0 ≤ 1-2*p*s by grind) (le_trans q.dp (q.steep s (le_trans l i) u))
  grind

theorem tControl (hc : CompleteUnit R) (q : Tilt T b p D) (l : 0 < s) (u : s < b) :
    b*y*(T s).v ≤ 2*s ∧ b*y*(T 0).d ≤ 2 := by
  obtain ⟨x,h,k,g⟩ := chord hc m.tc.diff (le_refl _) l
  obtain ⟨t,i,j,w⟩ := chord hc m.tc.diff (le_of_lt l) u
  obtain ⟨z,v,d,f⟩ := chord hc m.tc.diff (le_refl _) (lt_trans l u)
  have := m.tComp hc q (le_refl _) (le_of_lt v) (le_of_lt d)
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ b by grind)
  have := mul_le_mul_of_nonneg_left (m.tComp hc q (le_of_lt h) (by grind) (le_of_lt j))
    (mul_nonneg (le_of_lt l) (show 0 ≤ b-s by grind))
  rw [m.t0] at g
  have e := congrArg ((b-s) * ·) g
  have a := congrArg (s * ·) w
  have := m.t0
  have y0 := (m.tInc hc q (le_refl _) (le_of_lt l) (le_of_lt u)).2
  have := mul_nonneg (le_of_lt l) (show 0 ≤ (T s).v by grind)
  have b1 : b*(T 0).d ≤ 2*(T b).v := by grind
  have b2 : b*(T s).v ≤ 2*s*(T b).v := by grind
  have := mul_le_mul_of_nonneg_left b1 (le_of_lt m.yp)
  have := mul_le_mul_of_nonneg_left b2 (le_of_lt m.yp)
  have p₁ := (m.dp b (by grind) (le_refl _)).1
  unfold den at p₁
  have := mul_pos l p₁
  grind
#print axioms tControl
end Picture
end Correct
