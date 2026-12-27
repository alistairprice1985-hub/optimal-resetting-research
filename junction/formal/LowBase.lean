import Std

/-! Pointwise second jets. The components are ordinary derivatives, not Taylor coefficients. -/
open Std Lean.Grind Lean.Grind.OrderedRing
namespace YLow
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem product {x y a b : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : x ≤ a) (hyb : y ≤ b) : x*y ≤ a*b := by
  exact le_trans (mul_le_mul_of_nonneg_right hxa hy)
    (mul_le_mul_of_nonneg_left hyb (le_trans hx hxa))

theorem cancel {x a b : R} (hx : 0 < x) (h : x*a ≤ x*b) : a ≤ b := by
  by_cases h' : b < a
  · have := mul_lt_mul_of_pos_left h' hx
    grind
  grind

structure Jet (R : Type) where
  v : R
  d : R
  dd : R

def add (x y : Jet R) : Jet R := ⟨x.v+y.v, x.d+y.d, x.dd+y.dd⟩
def times (x y : Jet R) : Jet R :=
  ⟨x.v*y.v, x.d*y.v+x.v*y.d, x.dd*y.v+2*x.d*y.d+x.v*y.dd⟩
def rate (r : R) : Jet R := ⟨r,1,0⟩
def cross (l : R) (m : Jet R) : R := m.dd+2*l*m.d
def interval (P S x : Jet R) := add P (times S x)
def junction (r : R) (V W x : Jet R) := add V (times W (times (rate r) x))
def mean (r : R) (P S V W x y : Jet R) :=
  add (interval P S x) (times (junction r V W x) y)

structure Tail (x : Jet R) : Prop where
  nn : 0 ≤ x.v
  dec : 0 ≤ -x.d
  cvx : 0 ≤ x.dd
  moment : 2*x.d^2 ≤ x.v*x.dd

theorem Tail.square {x : Jet R} (h : Tail x) (l : R) :
    0 ≤ x.dd+4*l*x.d+2*l^2*x.v := by
  have hv := h.nn
  have hm := h.moment
  by_cases hp : 0 < x.v
  · have hs := sq_nonneg (a:=x.d+l*x.v)
    apply cancel hp
    grind
  have he : x.v = 0 := by grind
  rw [he] at hm
  have hd : x.d = 0 := by
    by_cases h1 : 0 < x.d
    · have := mul_pos h1 h1
      grind
    by_cases h2 : x.d < 0
    · have h3 : 0 < -x.d := by grind
      have := mul_pos h3 h3
      grind
    grind
  have := h.cvx
  rw [hd,he]
  grind

/-- Quantitative upward crossing, at any rate, for the interval term. -/
theorem intervalCross {P S x : Jet R} {l : R}
    (p1 : 0 ≤ P.d) (p2 : 1 ≤ 360*P.dd)
    (s0 : 0 ≤ S.v) (s2 : 0 ≤ S.dd)
    (hl : 0 ≤ l) (ratio : S.d = l*S.v) (hx : Tail x) :
    1 ≤ 360*cross l (interval P S x) := by
  have a := mul_nonneg hl p1
  have b := mul_nonneg s2 hx.nn
  have d := mul_nonneg s0 (hx.square l)
  unfold cross interval add times
  dsimp
  rw [ratio]
  grind

theorem intervalStrict {P S x : Jet R} {l : R}
    (p1 : 0 ≤ P.d) (p2 : 1 ≤ 360*P.dd)
    (s0 : 0 ≤ S.v) (s2 : 0 ≤ S.dd)
    (hl : 0 ≤ l) (ratio : S.d = l*S.v) (hx : Tail x)
    (stationary : (interval P S x).d = 0) :
    0 < (interval P S x).dd := by
  have h := intervalCross p1 p2 s0 s2 hl ratio hx
  unfold cross at h
  rw [stationary] at h
  grind

structure Arm (K r : R) (x : Jet R) : Prop extends Tail x where
  cube : x.v^3 ≤ 3*K*(-x.d)
  bernstein : 0 ≤ x.v+r*x.d

structure Path (K c : R) (P S V W : Jet R) : Prop where
  p0 : P.v ≤ K
  p1 : 0 ≤ P.d
  p1u : P.d ≤ K^2
  p2 : 1 ≤ 360*P.dd
  s0 : 1 ≤ S.v
  s0u : S.v ≤ 2
  s1 : 0 ≤ S.d
  s1u : S.d ≤ K
  s2 : 0 ≤ S.dd
  v0 : c ≤ V.v
  v0u : V.v ≤ 4*c
  v1 : 0 ≤ V.d
  v1u : V.d ≤ 4*c*K
  v2 : 0 ≤ V.dd
  w0 : 0 ≤ W.v
  w0u : W.v ≤ 4*c
  w1 : 0 ≤ W.d
  w1u : W.d ≤ 4*c*K
  w2 : 0 ≤ W.dd

end YLow
