import PlaceBand
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w δ A : R} {j i n m k : Nat}

variable [Euclidean R]
/-- The interval of admissible prescriptions has width at least 2t/n
    for the fixed choice 4δn=1. Its width is independent of d. -/
theorem placeWidth (p : 0<t) (i : 1≤(n:R)) (a : 0<δ) (e : 4*δ*(n:R)=1) (d : R) :
    2*t≤(n:R)*(rate t d δ-rate t d (-δ)) := by
  have := mul_le_mul_of_nonneg_left i (show 0≤4*δ by grind)
  have v := rateId (show 0<lessY δ by unfold lessY;grind) t d
  have w := rateId (show 0<lessY (-δ) by unfold lessY;grind) t d
  unfold plusY lessY at v w
  have g : (1-δ^2)^2*(rate t d δ-rate t d (-δ))=8*t*δ*(1+δ^2) := by
    have := congrArg (fun x => (1+δ)^2*x) v
    have := congrArg (fun x => (1-δ)^2*x) w
    grind
  have k : (1-δ^2)^2*((n:R)*(rate t d δ-rate t d (-δ)))=2*t*(1+δ^2) := by
    have := congrArg (fun x => x*(n:R)) g
    have := congrArg (fun x => x*t*(1+δ^2)) e
    grind
  have := mul_le_mul_of_nonneg_right (show δ≤1 by grind) (le_of_lt a)
  have u : 0<1-δ^2 := by grind
  apply (mul_le_mul_iff_of_pos_left (show 0<(1-δ^2)^2 by have := mul_pos u u;grind)).mp
  rw [k]
  have := mul_nonneg (le_of_lt p) (mul_nonneg (sq_nonneg (a:=δ)) (show 0≤3-δ^2 by grind))
  grind
#print axioms placeWidth
end Optical.Taper
