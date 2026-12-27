import CorrectEndpoint
import CorrectForm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol GreenArm
namespace Cell
variable {K L m k a b u v d x y e q : R} {w : R → R}
theorem longBound {s : Segment (layer a (a+d) K) L K} (p : Solver s) (ha : 0≤a) (hd : 0≤d)
    (fit : a+d≤L) (hk : 1≤K) : 3*Raw.moment p ≤ (3*a+d)*p.model.mass+10*L^2 := by
  obtain ⟨e,f⟩ := longForm p ha hd fit
  have l := s.len
  have z := mp p
  have m := mul_nonneg (show 0≤K-1 by grind) hd
  have j : 6*a*L-3*a^2+3*d*(L-a)-d^2≤9*L^2 := by
    have := mul_le_mul_of_nonneg_right (show a≤L by grind) (le_of_lt l)
    have := mul_le_mul_of_nonneg_right (show d≤L by grind) (le_of_lt l)
    have := mul_nonneg ha hd
    have := sq_nonneg (a:=a)
    have := sq_nonneg (a:=d)
    grind
  have x := mul_le_mul_of_nonneg_left j m
  have u : (K-1)*d≤p.model.mass := by grind
  have := mul_le_mul_of_nonneg_left (YLow.product m m u u) (show 0≤3*a+d by grind)
  have := mul_nonneg m (sq_nonneg (a:=L))
  have b := congrArg (fun y => y*L^2) e
  dsimp only at b
  have k : Raw.moment p*p.model.mass=p.model.loss 0 := by
    unfold Raw.moment;rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  apply (mul_le_mul_iff_of_pos_right z).mp
  rw [Semiring.mul_assoc,k]
  have := mul_pos l (mul_pos l l)
  grind
#print axioms longBound
end Cell
end Correct
