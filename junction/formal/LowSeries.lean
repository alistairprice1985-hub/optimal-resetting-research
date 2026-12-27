import LowMean
open Std Lean.Grind Lean.Grind.OrderedRing
namespace YLow
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K r c u : R} {P S V W x y : Jet R}

/-- Finite nonnegative partial sums with a geometric majorant. -/
def partialSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => partialSum f n + f n

/-- Encode convergence by the least upper bound property. -/
def Dominated (z B : R) : Prop :=
  ∃ (f a : Nat → R),
    (∀ i, 0 ≤ f i) ∧ (∀ i, f i ≤ a i) ∧ 2*a 0 ≤ B ∧
    (∀ i, 2*a (i+1) ≤ a i) ∧
    (∀ n, partialSum f n ≤ z) ∧
    (∀ b, (∀ n, partialSum f n ≤ b) → z ≤ b)

theorem seriesBound {z B : R} (h : Dominated z B) : 0 ≤ z ∧ z ≤ B := by
  obtain ⟨f,a,fn,fa,h0,ht,lower,upper⟩ := h
  refine ⟨lower 0,upper B ?_⟩
  intro n
  have t : partialSum f n + 2*a n ≤ B := by
    induction n with
    | zero => rw [partialSum]; grind
    | succ n ih =>
      have := ht n
      have := fa n
      rw [partialSum]
      grind
  have := le_trans (fn n) (fa n)
  grind

/-- The leading term is A (one or a segment length).
    The remaining terms and the derivative each have geometric majorants. -/
structure Segment (K A : R) (X : Jet R) : Prop where
  base : 0 ≤ A
  rem : Dominated (X.v-A) A
  deriv : Dominated X.d (K*A)
  cvx : 0 ≤ X.dd

theorem segmentBounds {A : R} {X : Jet R} (h : Segment K A X) :
    A ≤ X.v ∧ X.v ≤ 2*A ∧ 0 ≤ X.d ∧ X.d ≤ K*A := by
  have := seriesBound h.rem
  have := seriesBound h.deriv
  grind

theorem segmentProduct {A : R} {X Y : Jet R} (hk : 0 ≤ K)
    (h : Segment K A X) (j : Segment K c Y) (ha : A ≤ 1) :
    A*c ≤ (times X Y).v ∧ (times X Y).v ≤ 4*c ∧
    0 ≤ (times X Y).d ∧ (times X Y).d ≤ 4*c*K ∧ 0 ≤ (times X Y).dd := by
  obtain ⟨x1,x2,x3,x4⟩ := segmentBounds h
  obtain ⟨y1,y2,y3,y4⟩ := segmentBounds j
  have t0 := product h.base j.base x1 y1
  have xn := le_trans h.base x1
  have yn := le_trans j.base y1
  have t1 := product xn yn x2 y2
  have t2 := product x3 yn x4 y2
  have t3 := product xn y3 x2 y4
  have t4 := mul_nonneg x3 yn
  have t5 := mul_nonneg xn y3
  have t6 := mul_nonneg h.cvx yn
  have t7 := mul_nonneg x3 y3
  have t8 := mul_nonneg xn j.cvx
  have t9 := mul_le_mul_of_nonneg_right ha j.base
  have t10 := mul_le_mul_of_nonneg_right t9 hk
  simp [times]
  grind

/-- P = (C-1)/r has leading second derivative 2*C₃. -/
structure Offset (K : R) (P : Jet R) : Prop where
  val : Dominated P.v K
  deriv : Dominated P.d (K^2)
  third : ∃ q, 1 ≤ 720*q ∧ 2*q ≤ P.dd

theorem pathFromSeries {b : R} {Cb Sb Sc : Jet R}
    (hk : 0 ≤ K) (hb : b ≤ 1)
    (off : Offset K P) (s : Segment K 1 S)
    (cb : Segment K 1 Cb) (sb : Segment K b Sb) (sc : Segment K c Sc) :
    Path K c P S (times Cb Sc) (times Sb Sc) := by
  obtain ⟨q,q1,q2⟩ := off.third
  obtain ⟨s1,s2,s3,s4⟩ := segmentBounds s
  obtain ⟨v1,v2,v3,v4,v5⟩ := segmentProduct hk cb sc (le_refl _)
  obtain ⟨w1,w2,w3,w4,w5⟩ := segmentProduct hk sb sc hb
  have a := mul_nonneg sb.base sc.base
  have h0 := seriesBound off.val
  have h1 := seriesBound off.deriv
  constructor <;> first | assumption | exact s.cvx | grind

end YLow
