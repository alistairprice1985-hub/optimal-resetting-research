import LowBase
import MomentsCalc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r K L m : R} {F P S V W B x y : Jet R}

/-- A bound on the integrated squared tail, after multiplication by 3K,
and the resulting sharp elementary maximization over the total mass. -/
theorem massSlope (hk : 0 < K) (hm : 0 < m)
    (cap : 9*K*L^2 ≤ 2) {d : R} (tail : 3*K*(-d) ≤ 3*K*m^2*L-2*m^3) :
    0 ≤ m+12*d := by
  have sm := sq_nonneg (a:=4*m-3*K*L)
  have h1 := mul_le_mul_of_nonneg_left cap (show 0 ≤ K by grind)
  have h2 := mul_le_mul_of_nonneg_left (show 24*K*m*L-16*m^2 ≤ 2*K by grind)
    (show 0 ≤ m by grind)
  apply YLow.cancel hk
  grind

structure Shape (r : R) (F : Jet R) : Prop where
  nonneg : 0 ≤ F.v
  inc : 0 ≤ F.d
  convex : 0 ≤ F.dd
  slope : F.v ≤ (12+r)*F.d

structure Small (r : R) (x : Jet R) : Prop extends Tail x where
  slope : 0 ≤ x.v+(12+r)*x.d

theorem Shape.add (a : Shape r S) (b : Shape r V) : Shape r (YLow.add S V) := by
  obtain ⟨_,_,_,_⟩ := a
  obtain ⟨_,_,_,_⟩ := b
  constructor <;> simp only [YLow.add] <;> grind

theorem Shape.mulSlope (a : Shape r S) (b : Small r x) : 0 ≤ S.d*x.v+S.v*x.d := by
  have p := mul_le_mul_of_nonneg_left a.slope b.dec
  have q := mul_nonneg a.inc b.slope
  grind

theorem Tail_zero (a : Tail x) (z : x.v=0) : x.d=0 := by
  have h := a.moment
  rw [z] at h
  have f := a.dec
  by_cases l : x.d < 0
  · have := mul_pos_of_neg_of_neg l l
    grind
  grind

theorem armShape (hr : 0 ≤ r) (a : Shape r W) (b : Small r x) :
    Shape r (times W (times (rate r) x)) := by
  have y0 := mul_nonneg hr b.nn
  have y1 : 0 ≤ x.v+r*x.d := by have := b.slope; have := b.dec; grind
  have prod0 := mul_nonneg a.nonneg y0
  have prod1 := mul_nonneg a.inc y0
  have prod2 := mul_nonneg a.nonneg y1
  have prod3 := mul_nonneg a.convex y0
  have prod4 := mul_le_mul_of_nonneg_right a.slope y0
  have prod5 := mul_nonneg (show 0 ≤ 12+r by grind) prod2
  constructor <;> simp only [times,rate]
  · grind
  · grind
  · by_cases e : x.v=0
    · have z := Tail_zero b.toTail e
      have := mul_nonneg a.nonneg (mul_nonneg hr b.cvx)
      rw [e,z]
      grind
    have xp : 0 < x.v := by have := b.nn; grind
    have h1 := mul_nonneg (a.mulSlope b) y1
    have h2 := mul_le_mul_of_nonneg_left b.moment (mul_nonneg hr a.nonneg)
    have h3 := mul_nonneg prod3 b.nn
    apply YLow.cancel xp
    grind
  · grind

theorem junctionShape (hr : 0 ≤ r) (v : Shape r V) (w : Shape r W) (b : Small r x) :
    Shape r (junction r V W x) := v.add (armShape hr w b)

#print axioms massSlope
#print axioms junctionShape
end Short
