import BridgePath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {q : Model R} {M : R}

theorem magRad (x y : R) :
    (mag (C.mk x y))^2 = rad 0 x y := by
  rw [magSq]; unfold rad; dsimp only; grind

theorem half_geometry (hz : 0 < Z) (px : 0 < x) (center : rad Z x y ≤ Z^2)
    (r : R) (eq : 4*r = x) (circle : rad 0 a b = r^2) :
    0 < x+a ∧ (mag (C.mk (x+a) (y+b)))^2 ≤ 9*Z^2 := by
  have nn : 0 ≤ r := by grind
  have pr : 0 < r := by grind
  have bx := (rect hz center).2.1
  have left := (rect pr (show rad 0 a b ≤ r^2 by grind)).1
  refine ⟨by grind,?_⟩
  have z : mag (C.mk (x-Z) y) ≤ Z := by
    apply sq_le (by grind)
    rw [magSq]
    exact center
  have b1 : mag (C.mk a b) = r := sq_eq (magNN _) nn (by rw [magRad,circle])
  have w : mag (C.mk x y) ≤ 2*Z := by
    have t := magAdd (real Z) (C.mk (x-Z) y)
    have e : real Z+C.mk (x-Z) y = C.mk x y := by
      change C.mk (Z+(x-Z)) (0+y) = _
      congr 1 <;> grind
    rw [e,magReal (by grind)] at t
    grind
  have q : mag (C.mk (x+a) (y+b)) ≤ 3*Z := by
    have t : mag (C.mk (x+a) (y+b)) ≤ mag (C.mk x y)+mag (C.mk a b) := magAdd (C.mk x y) (C.mk a b)
    grind
  have := Count.product (magNN _) (magNN _) q q
  grind

theorem square_geometry (ht : 0 < t) (outer : rad 0 x y = (8*t)^2)
    (inside : rad 0 a b ≤ (t^2)^2) :
    mag (C.mk x y*C.mk x y + C.mk a b) < 90*t^2 := by
  have l : mag (C.mk a b) ≤ t^2 := sq_le sq_nonneg (by rw [magRad]; exact inside)
  have v := magAdd (C.mk x y*C.mk x y) (C.mk a b)
  rw [magMul,show mag (C.mk x y)*mag (C.mk x y)=(mag (C.mk x y))^2 by grind,
    magRad,outer] at v
  have := square ht
  grind

theorem Reference.localBound (p : Reference q (Z^2) M)
    (hz : 0 < Z) (px : 0 < x) (center : rad Z x y ≤ Z^2)
    (eq : 4*r=x) (circle : rad 0 a b = r^2) :
    (x+a)^8*sqn (mean q (C.mk (x+a) (y+b)*C.mk (x+a) (y+b))) ≤
      (2^64*2916000*Z^4*M)^2 := by
  let z := C.mk (x+a) (y+b)
  obtain ⟨g,h⟩ := half_geometry hz px center r eq circle
  have v := p.half (square hz) z g h
  have nn := mul_nonneg (show 0 ≤ z.re^4 by have := sq_nonneg (a:=z.re^2); grind)
    (magNN (mean q (z*z)))
  have w : (z.re^4*mag (mean q (z*z)))^2 ≤ (2^64*2916000*(Z^2)^2*M)^2 :=
    powWeak nn v 2
  rw [Moments.pow_mul_base,magSq] at w
  change z.re^8*sqn (mean q (z*z)) ≤ _
  unfold sqn
  grind

#print axioms Reference.localBound

end Bridge
