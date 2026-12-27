import GrowthBand
import DiskPartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w δ A : R} {j i n m k : Nat}

private theorem rateScale (l : 0<lessY y) (t d : R) :
    (lessY y)^2*rate t d y=t*((plusY y)^2-d^2*(lessY y)^2) := by
  have j := Field.mul_inv_cancel (show lessY y≠0 by grind)
  have := congrArg (fun a => a^2) j
  unfold rate;grind

/-- The order of rates is the order of interpolation coordinates on
    the whole physical Cayley range. The constant shift is unrestricted. -/
theorem rateStrict (p : 0<t) (d : R) (l : -1<x) (j : x<y) (h : y<1) :
    rate t d x<rate t d y := by
  have a : 0<lessY x := by unfold lessY;grind
  have b : 0<lessY y := by unfold lessY;grind
  have m := mul_pos (show 0<plusY x by unfold plusY;grind) b
  have z := mul_pos (show 0<plusY y*lessY x-plusY x*lessY y by unfold plusY lessY;grind)
    (show 0<plusY y*lessY x+plusY x*lessY y by
      have := mul_pos (show 0<plusY y by unfold plusY;grind) a;grind)
  have := mul_pos p z
  have := congrArg (fun v => (lessY y)^2*v) (rateScale a t d)
  have := congrArg (fun v => (lessY x)^2*v) (rateScale b t d)
  apply (mul_lt_mul_iff_of_pos_left (mul_pos (mul_pos a a) (mul_pos b b))).mp
  grind

theorem ratePositive (p : 0<t) (j : 0≤d)
    (l : x<1) (a : d*lessY x<plusY x) : 0<rate t d x := by
  have b : 0<lessY x := by unfold lessY;grind
  have y := mul_nonneg j (le_of_lt b)
  have := mul_pos (show 0<plusY x-d*lessY x by grind) (show 0<plusY x+d*lessY x by grind)
  apply (mul_lt_mul_iff_of_pos_left (show 0<(lessY x)^2 by have := mul_pos b b;grind)).mp
  rw [rateScale b,Semiring.mul_zero]
  exact mul_pos p (by grind)

theorem rateInjective (p : 0<t) (l : -1<x) (u : x<1) (h : -1<y) (v : y<1)
    (e : rate t d x=rate t d y) : x=y := by
  by_cases a : x<y
  · have := rateStrict p d l a v;grind
  by_cases b : y<x
  · have := rateStrict p d h b u;grind
  grind

theorem rateInverse (hc : CompleteUnit R) (p : 0<t) (d : R) (q : 0<r) :
    ∃ y,-1<y ∧ y<1 ∧ rate t d y=r := by
  have h := mul_pos q (inv_pos_iff.mpr p)
  obtain ⟨s,a,b⟩ := DiskProof.positiveRoot hc (show 0<r*t⁻¹+d^2 by have := sq_nonneg (a:=d);grind)
  let y := (s-1)*(s+1)⁻¹
  have i : y*(s+1)=s-1 := by
    unfold y;rw [Semiring.mul_assoc,Field.inv_mul_cancel (show s+1≠0 by grind),Semiring.mul_one]
  have z : 0<s+1 := by grind
  have l : -1<y := (mul_lt_mul_iff_of_pos_right z).mp (by grind)
  have k : y<1 := (mul_lt_mul_iff_of_pos_right z).mp (by grind)
  have w : plusY y=s*lessY y := by unfold plusY lessY;grind
  have e : t*(s^2-d^2)=r := by
    have := congrArg (fun x => r*x) (Field.mul_inv_cancel (show t≠0 by grind))
    rw [b];grind
  have v : 0<lessY y := by unfold lessY;grind
  refine ⟨y,l,k,?_⟩
  have j := rateScale v t d
  rw [w] at j
  have := congrArg (fun x => (lessY y)^2*x) e
  have g : (lessY y)^2≠0 := by have := mul_pos v v;grind
  grind
#print axioms rateInverse
#print axioms rateStrict
end Optical.Taper
