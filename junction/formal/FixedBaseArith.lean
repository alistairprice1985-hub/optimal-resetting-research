import LowBase

/-! Elementary bounds for the balanced two-arm case. The argument
    uses no division by a response or by the short length. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Prism.Horizon.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {p s t c d e A B M x y l w : R}

/-- Bound the loss of one response using the lower estimate for the other. -/
theorem loss (hp : 0 < p) (hb : 0 < B) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (lower : B ≤ (1+t*(e*B))*y)
    (bal : 64*w ≤ p*B) (cap : 8*t*e*w ≤ p) : 4*w*x ≤ p*x*y := by
  apply YLow.cancel hb
  have h₀ := mul_le_mul_of_nonneg_left lower (mul_nonneg hw hx)
  have h₁ := mul_le_mul_of_nonneg_right bal (mul_nonneg hx hy)
  have h₂ := mul_le_mul_of_nonneg_right cap
    (mul_nonneg (le_of_lt hb) (mul_nonneg hx hy))
  have h₃ := mul_nonneg (le_of_lt hp) (mul_nonneg (le_of_lt hb) (mul_nonneg hx hy))
  grind

/-- A positive rate at or below the comparison scale is worse than zero. -/
theorem above (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (ha : 0 < A) (hb : 0 < B) (h₁ : 64*d*A ≤ p*B) (h₂ : 64*c*e*B ≤ p*A)
    (scale : 8*s*(A+c*B)*d*e = p) (ht : 0 < t) (h : t ≤ s)
    (hx : 0 < x) (hy : 0 < y)
    (u : A ≤ (1+t*(d*A))*x) (v : B ≤ (1+t*(e*B))*y) :
    A+c*B < x+c*y+t*p*x*y := by
  have dA := mul_pos hd ha
  have cB := mul_pos hc hb
  have eB := mul_pos he hb
  have ceB := mul_pos (mul_pos hc he) hb
  have h₀ := mul_le_mul_of_nonneg_right h
    (le_of_lt (mul_pos (mul_pos (show 0 < A+c*B by grind) hd) he))
  have h₃ := mul_pos (mul_pos ht he) dA
  have h₄ := mul_pos (mul_pos ht hd) ceB
  have r := loss hp hb (le_of_lt dA) (le_of_lt hx) (le_of_lt hy) v
    (by grind) (by grind)
  have q := loss hp ha (le_of_lt ceB) (le_of_lt hy) (le_of_lt hx) u
    (by grind) (by grind)
  have a := mul_le_mul_of_nonneg_left v (le_of_lt hc)
  have z := mul_le_mul_of_nonneg_left r (le_of_lt ht)
  have w := mul_le_mul_of_nonneg_left q (le_of_lt ht)
  have k := mul_pos (mul_pos ht hp) (mul_pos hx hy)
  grind

theorem scaleLower (hp : 0 < p) (hs : 0 < s) (hd : 0 < d)
    (scale : 8*s*M*d*e=p) (cap : 64*e*M ≤ 2*p*A) :
    4 ≤ s*d*A := by
  have h := mul_le_mul_of_nonneg_left cap (le_of_lt (mul_pos hs hd))
  apply YLow.cancel hp
  grind

theorem fraction (ha : 0 < A) (hx : 0 ≤ x)
    (large : 4 ≤ s*d*A) (u : A ≤ (1+s*(d*A))*x) : 4 ≤ 5*s*d*x := by
  have h := mul_le_mul_of_nonneg_right large hx
  apply YLow.cancel ha
  grind

/-- Both scaled arm factors are at least 4/5 at the comparison point. -/
theorem anchor (hp : 0 < p) (hc : 0 < c) (cc : c ≤ 1)
    (hd : 0 < d) (he : 0 < e) (ha : 0 < A) (hb : 0 < B)
    (sd : 64*d ≤ p) (se : 64*e ≤ p)
    (h₁ : 64*d*A ≤ p*B) (h₂ : 64*c*e*B ≤ p*A)
    (hs : 0 < s) (scale : 8*s*(A+c*B)*d*e=p)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u : A ≤ (1+s*(d*A))*x) (v : B ≤ (1+s*(e*B))*y) :
    128*(A+c*B) ≤ 25*(s*p*x*y) := by
  have h₀ := mul_le_mul_of_nonneg_right se (le_of_lt ha)
  have h₃ := mul_le_mul_of_nonneg_right sd (le_of_lt (mul_pos hc hb))
  have h₄ := mul_le_mul_of_nonneg_right cc (le_of_lt (mul_pos hp hb))
  have k := scaleLower hp hs hd scale (A:=A) (by grind)
  have g := scaleLower hp hs he (M:=A+c*B) (e:=d) (by grind) (A:=B) (by grind)
  have i := fraction ha hx k u
  have j := fraction hb hy g v
  have a : (0:R) ≤ 4 := by grind
  have b := mul_pos hc hb
  have z := mul_le_mul_of_nonneg_left (YLow.product a a i j)
    (show 0 ≤ 8*(A+c*B) by grind)
  have y₀ := congrArg (fun v => v*(s*x*y)) scale
  dsimp only at y₀
  grind

#print axioms above
#print axioms anchor
end Prism.Horizon.Fixed

