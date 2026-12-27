import TreeTheorem
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Angle
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r q : R} {F P S V W x y : Jet R}

/-- The additional slope assumptions needed for the bound with a fixed split. -/
def Slope (F x : Jet R) : Prop := 0 ≤ F.d*x.v+F.v*x.d

theorem slope (d : 0 ≤ F.d) (u : F.v ≤ q*F.d) (p : Tail x) (z : 0 ≤ x.v+q*x.d) :
    Slope F x := by
  have := mul_le_mul_of_nonneg_left u p.dec
  have := mul_nonneg d z
  unfold Slope
  grind

theorem arm (hr : 0 ≤ r) (a : Shape r W) (b : Tail x)
    (y1 : 0 ≤ x.v+r*x.d) (m : Slope W x) :
    Shape r (times W (times (rate r) x)) := by
  have y0 := mul_nonneg hr b.nn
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
    · have z := Tail_zero b e
      have := mul_nonneg a.nonneg (mul_nonneg hr b.cvx)
      rw [e,z]
      grind
    have xp : 0 < x.v := by have := b.nn; grind
    unfold Slope at m
    have h1 := mul_nonneg m y1
    have h2 := mul_le_mul_of_nonneg_left b.moment (mul_nonneg hr a.nonneg)
    have h3 := mul_nonneg prod3 b.nn
    apply YLow.cancel xp
    grind
  · grind

theorem junctionSlope (hr : 0 ≤ r) (a : Shape r W) (b : Tail x)
    (y1 : 0 ≤ x.v+r*x.d) (m : Slope W x) (l : Slope V x) :
    Slope (junction r V W x) x := by
  unfold Slope at *
  have := mul_nonneg m (mul_nonneg hr b.nn)
  have := mul_nonneg (mul_nonneg a.nonneg y1) b.nn
  simp only [junction,YLow.add,times,rate]
  grind

theorem localProof (hr : 0 ≤ r) (p1 : 0 ≤ P.d) (p2 : 0 < P.dd) (hi : r ≤ 24*P.v)
    (s : Shape r S) (v : Shape r V) (w : Shape r W) (pv : 0 < V.v)
    (a : Tail x) (b : Tail y) (e : 0 ≤ x.v+r*x.d)
    (i : Slope S x) (j : Slope V x) (k : Slope W x) :
    0 < (junction r V W x).v ∧
    0 < twist (junction r V W x) (YLow.mean r P S V W x y) ∧
    r ≤ 24*(YLow.mean r P S V W x y).v := by
  have z := arm hr w a e k
  have b1 : Shape r (junction r V W x) := v.add z
  have bp : 0 < (junction r V W x).v := by
    have := z.nonneg
    simp only [junction,YLow.add]
    grind
  refine ⟨bp,?_,?_⟩
  · have t := junctionSlope hr w a e k j
    unfold Slope at t i
    have l := twistMul s b1 a (mul_nonneg t i)
    have rr := twistSquare b1 b
    have pp : 0 < twist (junction r V W x) P := by
      have := mul_pos bp p2
      have := mul_nonneg b1.inc p1
      unfold twist
      grind
    unfold YLow.mean YLow.interval
    rw [twistAdd, twistAdd]
    grind
  have := mul_nonneg b1.nonneg b.nn
  have := mul_nonneg s.nonneg a.nn
  simp only [YLow.mean,YLow.interval,YLow.add,times]
  grind

#print axioms localProof
end Short.Angle
