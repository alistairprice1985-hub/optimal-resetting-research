import CorrectLimit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {H D g z v B k : R}

def peak (H D g z v : R) := (H-D*v)*z-g*z^2

structure Obstacle (H D g z v B : R) : Prop where
  vp : 0 ≤ v
  zp : 0 ≤ z
  gp : 0 < g
  dp : 0 < D
  bp : 0 < B
  test : ∀ x, 0 < x → x ≤ v*(x^2*peak H D g z v+B)

namespace Obstacle
variable (a : Obstacle H D g z v B)
include a

theorem positive : 0 < v := by
  have := a.test 1 zero_lt_one
  have := a.vp
  by_cases h : v=0
  · subst v; grind
  grind

theorem first : 1 ≤ 4*v^2*B*peak H D g z v := by
  have p := mul_pos a.positive a.bp
  have k := a.test (2*v*B) (by grind)
  apply (mul_le_mul_iff_of_pos_left p).mp
  grind

theorem rise : 0 < z ∧ 0 < H-D*v := by
  have i := a.first
  have vp := a.positive
  have p : 0 < 4*v^2*B := by
    have := mul_pos (mul_pos vp vp) a.bp
    grind
  have u : 0 < peak H D g z v := (mul_lt_mul_iff_of_pos_left p).mp (by grind)
  unfold peak at u
  have := mul_nonneg (le_of_lt a.gp) (sq_nonneg (a:=z))
  have := a.zp
  have zp : 0 < z := by
    by_cases e : z=0
    · subst z; grind
    grind
  exact ⟨zp,(mul_lt_mul_iff_of_pos_right zp).mp (by grind)⟩

theorem sharp (p : 0 < k) (e : 1 ≤ k*v^2*B*peak H D g z v) :
    64*D^2*g ≤ k*B*H^4 := by
  have d : 0 < D^2 := by have := mul_pos a.dp a.dp; grind
  have i := mul_pos (mul_pos p (mul_pos a.positive a.positive)) a.bp
  have u : 4*g*peak H D g z v ≤ (H-D*v)^2 := by
    have := sq_nonneg (a:=H-D*v-2*g*z)
    unfold peak
    grind
  have l := mul_le_mul_of_nonneg_left e (show 0 ≤ 64*D^2*g by have := mul_pos d a.gp; grind)
  have j := mul_le_mul_of_nonneg_left u (show 0 ≤ 16*D^2*(k*v^2*B) by have := mul_pos d i; grind)
  have z₀ := sq_nonneg (a:=H-2*D*v)
  have r := mul_pos (mul_pos a.dp a.positive) a.rise.2
  have lo : 0 ≤ H^2-4*D*v*(H-D*v) := by grind
  have hi : 0 ≤ H^2+4*D*v*(H-D*v) := by grind
  have := mul_nonneg (le_of_lt (mul_pos p a.bp)) (mul_nonneg lo hi)
  grind

theorem endpoint (extra : ∀ t : R, 0 < t → t ≤ 1 →
    z*(1-t) ≤ 3*v*B*(z*v*peak H D g z v)) :
    64*D^2*g ≤ 3*B*H^4 := by
  apply a.sharp (by grind)
  apply (mul_le_mul_iff_of_pos_left a.rise.1).mp
  by_cases h : 1 ≤ 3*v^2*B*peak H D g z v
  · exact mul_le_mul_of_nonneg_left h (le_of_lt a.rise.1)
  obtain ⟨t,tp,lt,ut⟩ := smaller (show 0 < 1-3*v^2*B*peak H D g z v by grind) (zero_lt_one (R:=R))
  have := mul_lt_mul_of_pos_left lt a.rise.1
  have := extra t tp (le_of_lt ut)
  grind

theorem interior : 16*D^2*g ≤ B*H^4 := by
  have := a.sharp (show (0:R)<4 by grind) a.first
  grind

#print axioms interior
#print axioms endpoint
end Obstacle
end Correct
