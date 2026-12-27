import CorrectUpper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {H A B d c x z e E δ : R}
/-- x=ε/√r, z=r/ε, E denotes the objective after division by ε².
The denominator majorant has coefficients A=1/v, d=ε³/(vt). -/
structure Energy (H A B d c x z e E : R) : Prop where
  ep : 0 < e
  xp : 0 ≤ x
  zp : 0 ≤ z
  tie : x^2*z=e
  tiny : e ≤ 1
  ap : 0 ≤ A
  dp : 0 ≤ d
  hp : 0 ≤ H
  cp : 0 < c
  data : ∃ u f, 0 ≤ f ∧ 1 ≤ (1+e^2*(A*x+d*x^2))*u ∧
    1+e^2*(c*z^2-H*z+B*x^2) ≤ f ∧ f*u ≤ 1+e^2*E

namespace Energy
variable (h : Energy H A B d c x z e E)
include h
theorem floor (n : E ≤ 0) :
    c*z^2-H*z+(B-d)*x^2-A*x ≤ E := by
  obtain ⟨u,f,p,l,m,j⟩ := h.data
  have a := mul_nonneg h.ap h.xp
  have b := mul_nonneg h.dp (sq_nonneg (a:=x))
  have e2 := mul_pos h.ep h.ep
  have t : 0 ≤ e^2*(A*x+d*x^2) := mul_nonneg sq_nonneg (by grind)
  have i := mul_le_mul_of_nonneg_left l p
  have v := mul_le_mul_of_nonneg_left j (show 0 ≤ 1+e^2*(A*x+d*x^2) by grind)
  have w := mul_le_mul_of_nonneg_left n (mul_nonneg t (sq_nonneg (a:=e)))
  apply (mul_le_mul_iff_of_pos_left e2).mp
  grind

theorem separate (p : 0 < δ) (n : E ≤ -δ) (x1 : x ≤ 1) (b : 0 ≤ B) :
    δ ≤ H*z+(A+d)*x := by
  have j := h.floor (by grind)
  have a := mul_nonneg (le_of_lt h.cp) (sq_nonneg (a:=z))
  have t := mul_nonneg b (sq_nonneg (a:=x))
  have v := mul_le_mul_of_nonneg_left x1 h.xp
  have := mul_le_mul_of_nonneg_left v h.dp
  grind

theorem high (n : E < 0) (b : 0 ≤ B) (u : 1 ≤ z) :
    c*z < H+A+d := by
  have j := h.floor (le_of_lt n)
  have v := mul_le_mul_of_nonneg_left u (sq_nonneg (a:=x))
  have := h.tie
  have := h.tiny
  have t : x^2 ≤ 1 := by grind
  have r : x ≤ 1 := by have := sq_nonneg (a:=x-1);grind
  have := mul_le_mul_of_nonneg_left (le_trans r u) h.ap
  have := mul_le_mul_of_nonneg_left (le_trans t u) h.dp
  have := mul_nonneg b (sq_nonneg (a:=x))
  apply (mul_lt_mul_iff_of_pos_right (show 0<z by grind)).mp
  grind

theorem low (n : E < 0) (u : 1 ≤ x) :
    (B-d)*x < H+A := by
  have j := h.floor (le_of_lt n)
  have v := mul_le_mul_of_nonneg_left (show 1 ≤ x^2 by have := sq_nonneg (a:=x-1);grind) h.zp
  have := h.tie
  have := h.tiny
  have r : z ≤ x := by grind
  have := mul_le_mul_of_nonneg_left r h.hp
  have := mul_nonneg (le_of_lt h.cp) (sq_nonneg (a:=z))
  apply (mul_lt_mul_iff_of_pos_right (show 0<x by grind)).mp
  grind
end Energy
#print axioms Energy.low
#print axioms Energy.high
#print axioms Energy.separate
end Correct
