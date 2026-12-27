import PlaceRate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w δ A : R} {j i n m k : Nat}

/-- Every strictly intermediate positive rate has a unique preimage in
    the corresponding open subinterval. -/
theorem rateOpen (hc : CompleteUnit R) (p : 0<t) (l : -1<x) (e₀ : x<y) (h : y<1) (q : 0<r)
    (a : rate t d x<r) (b : r<rate t d y) :
    ∃ z,x<z ∧ z<y ∧ rate t d z=r := by
  obtain ⟨z,u,v,e⟩ := rateInverse hc p d q
  refine ⟨z,?_,?_,e⟩
  · by_cases i : z<x
    · have := rateStrict p d u i (by grind);grind
    grind
  by_cases i : y<z
  · have := rateStrict p d (by grind : -1<y) i v;grind
  grind

variable [Euclidean R]
theorem bandRate (j : 0≤d) (p : 0<t) (h : band d n y) :
    0<rate t d y := ratePositive p j h.2.1 h.2.2.1

theorem bandInterval (i : 1≤(n:R)) (j : 0≤d) (w : 32*d≤1) (p : 0<t)
    (a : 0<δ) (b : 4*δ*(n:R)≤1) :
    0<rate t d (-δ) ∧ rate t d (-δ)<rate t d 0 ∧ rate t d 0<rate t d δ := by
  have := mul_le_mul_of_nonneg_left i (show 0≤4*δ by grind)
  have y : patch (-δ) := by unfold patch;rw [normNeg (by grind)];grind
  exact ⟨bandRate j p (patch_band i w y),rateStrict p d (by grind) (by grind) (by grind),
    rateStrict p d (by grind) a (by grind)⟩

theorem inBand (hc : CompleteUnit R) (i : 1≤(n:R)) (j : 0≤d) (w : 32*d≤1)
    (p : 0<t) (a : 0<δ) (b : 4*δ*(n:R)≤1)
    (l : rate t d (-δ)<r) (h : r<rate t d δ) :
    ∃ z,band d n z ∧ norm z≤δ ∧ rate t d z=r := by
  have := mul_le_mul_of_nonneg_left i (show 0≤4*δ by grind)
  have q := (bandInterval i j w p a b).1
  obtain ⟨z,k,v,g⟩ := rateOpen hc p (by grind) (by grind) (by grind)
    (lt_trans q l) l h
  have m := normOf (le_of_lt k) (le_of_lt v)
  exact ⟨z,patch_band i w (by unfold patch;grind),m,g⟩

theorem nodeRadius (i : 1≤(n:R)) : ∃ δ:R,0<δ ∧ 4*δ*(n:R)=1 := by
  have q : 0<4*(n:R) := by grind
  exact ⟨(4*(n:R))⁻¹,inv_pos_iff.mpr q,by
    have := Field.inv_mul_cancel (show 4*(n:R)≠0 by grind);grind⟩
#print axioms inBand
end Optical.Taper
