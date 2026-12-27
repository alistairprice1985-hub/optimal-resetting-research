import CorrectRaw
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Short.RI GreenArm
variable {P X Y U W : R → Jet R} {b c r k j K L M : R} {w v : R → R}
open Short.Vol

theorem s2 (k : Kernel L) :
    Below L (mono 5) (Short.Vol.scale 120 (iter k.op (mono 1) 2)) := by
  have e := double (k:=k) (admissible (k.op.poly 1) 1)
    (nn (k.op.poly 1) (powerNN L 1) 1) (by grind) (s1 k)
  have t : ((3+2:Nat):R)*(((3+1:Nat):R)*6)=120 := by
    simp only [Semiring.natCast_succ,Semiring.natCast_zero];grind
  rw [t] at e;exact e

theorem baseQuad (l : b+c=1) :
    1 ≤ 3*b^4+10*b^2*c^2+3*c^4 := by
  have e : 1 ≤ 2*(b^2+c^2) := by
    have := sq_nonneg (a:=b-c)
    rw [show c=1-b by grind] at this ⊢;grind
  have h := mul_nonneg (show 0 ≤ 2*(b^2+c^2)-1 by grind)
    (show 0 ≤ b^2+c^2 by grind)
  rw [show c=1-b by grind] at h ⊢
  grind

theorem unitQuad {u v x y : R} (p : 0 < b) (q : 0 < c) (l : b+c=1)
    (a : b^3 ≤ 6*u) (d : c^3 ≤ 6*v)
    (i : b^5 ≤ 120*x) (j : c^5 ≤ 120*y) :
    1 ≤ 360*((b*c)⁻¹*(b*y+u*v+x*c)) := by
  have a₁ : 0 ≤ b^3 := High.pow_nn (le_of_lt p) 3
  have a₂ : 0 ≤ c^3 := High.pow_nn (le_of_lt q) 3
  have h := YLow.product a₁ a₂ a d
  have t := mul_le_mul_of_nonneg_right i (le_of_lt q)
  have r := mul_le_mul_of_nonneg_left j (le_of_lt p)
  have bc := mul_pos p q
  have := mul_le_mul_of_nonneg_left (baseQuad l) (le_of_lt bc)
  apply (mul_le_mul_iff_of_pos_left bc).mp
  rw [show b*c*(360*((b*c)⁻¹*(b*y+u*v+x*c)))=360*(b*c*(b*c)⁻¹)*(b*y+u*v+x*c) by grind,
     Field.mul_inv_cancel (by grind)]
  grind
#print axioms unitQuad
end Correct
