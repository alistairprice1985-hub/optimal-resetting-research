import DiskCauchy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F U V P Q : Plane R} {M : R}

theorem weightedCauchy (hc : CompleteUnit R) (hr : 0 < r) (h : Chart0 r U V P Q)
    (pa : 0 < A) (bn : 0 ≤ B) (b : ∀ x y, rad 0 x y = r^2 → norm U V x y*A ≤ B) :
    r^2*norm P Q 0 0*A ≤ B := by
  apply (le_mul_inv_iff_mul_le _ _ pa).mp
  exact cauchy hc hr h (mul_nonneg bn (by have := inv_pos_iff.mpr pa; grind))
    (fun i j g => (le_mul_inv_iff_mul_le _ _ pa).mpr (b i j g))

theorem normNN (U V : Plane R) (x y : R) : 0 ≤ norm U V x y := by
  have := sq_nonneg (a:=U x y)
  have := sq_nonneg (a:=V x y)
  unfold norm; grind

/-- Local chart of the translated map ξ ↦ M((x+iy+ξ)²).
    F is |H|². The derivative identity is the squared chain rule. -/
structure LocalMean (F : Plane R) (Z M x y r : R) (U V P Q : Plane R) : Prop where
  radius : 4*r=x
  chart : Chart0 r U V P Q
  chain : Z^4*norm P Q 0 0 = 4*(x^2+y^2)*M^2*F x y
  bound : ∀ i j, rad 0 i j = r^2 → (x+i)^8*norm U V i j ≤ (2^64*2916000*Z^4*M)^2

theorem LocalMean.derivative (hc : CompleteUnit R) (px : 0 < x)
    (h : LocalMean F Z M x y r U V P Q) :
    r^2*norm P Q 0 0*x^8 ≤ (16*(2^64*2916000*Z^4*M))^2 := by
  have p := h.radius
  apply weightedCauchy hc (by grind) h.chart (Moments.power_pos px 8) sq_nonneg
  intro i j e
  have s := (rect (show 0 < r by grind) (show rad 0 i j ≤ r^2 by grind)).1
  have t := Moments.pow_le px (show x ≤ 2*(x+i) by grind) 8
  rw [Moments.pow_mul_base] at t
  have := mul_le_mul_of_nonneg_right t (normNN U V i j)
  have := h.bound i j e
  grind

theorem LocalMean.growth (hc : CompleteUnit R) (hz : 0 < Z) (pm : 0 < M)
    (px : 0 < x) (nn : 0 ≤ F x y) (anchor : 1 ≤ 4*F Z 0)
    (h : LocalMean F Z M x y r U V P Q) :
    x^12*F x y ≤ 2^184*Z^12*F Z 0 := by
  have d := h.derivative hc px
  have p := h.radius
  have e := h.chain
  have w := mul_le_mul_of_nonneg_left d (High.pow_nn (show 0 ≤ Z by grind) 4)
  have t : Z^4*(r^2*norm P Q 0 0*x^8) = r^2*x^8*(4*(x^2+y^2)*M^2*F x y) := by
    rw [←e]; grind
  rw [t] at w
  have w2 : x^2*x^8*((x^2+y^2)*M^2*F x y) ≤ Z^4*(32*(2^64*2916000*Z^4*M))^2 := by
    rw [←p] at w ⊢
    grind
  have v := mul_nonneg (mul_nonneg (High.pow_nn (show 0 ≤ x by grind) 10)
    (sq_nonneg (a:=y))) (mul_nonneg (sq_nonneg (a:=M)) nn)
  have m : x^12*F x y ≤ 2^182*Z^12 := by
    apply (mul_le_mul_iff_of_pos_left (square pm)).mp
    have := High.pow_nn (show 0 ≤ Z by grind) 12
    have := mul_nonneg (sq_nonneg (a:=M)) (High.pow_nn (show 0 ≤ Z by grind) 12)
    grind
  have := mul_le_mul_of_nonneg_left anchor (High.pow_nn (show 0 ≤ Z by grind) 12)
  grind

theorem localTangent (hc : CompleteUnit R) (hz : 0 < Z) (pm : 0 < M)
    (cont : ∀ x y, 0 < x → Cont F x y) (nn : ∀ x y, 0 < x → 0 ≤ F x y)
    (anchor : 1 ≤ 4*F Z 0)
    (charts : ∀ x y, 0 < x → rad Z x y ≤ Z^2 →
      ∃ r U V P Q, LocalMean F Z M x y r U V P Q) : Tangent F Z (2^184) := by
  refine ⟨by grind,Moments.power_pos (by grind) _,cont,nn,?_⟩
  intro x y p t
  obtain ⟨r,U,V,P,Q,h⟩ := charts x y p t
  exact h.growth hc hz pm p (nn x y p) anchor

#print axioms localTangent

end DiskProof
