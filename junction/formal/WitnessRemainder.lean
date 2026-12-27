import WitnessCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable [Euclidean R] {u v' : C R} {T : R}

theorem Size.weightSum (a : Size B n x u) (b : Size B n x v') (p : 2≤B) (q : 0≤x) :
    Size B (n+1) x (u+v') := by
  have h := mul_le_mul_of_nonneg_right p
    (mul_nonneg (High.pow_nn (show 0≤B by grind) n) q)
  have := magAdd u v'
  unfold Size at *
  rw [Semiring.pow_succ]
  grind

theorem Size.wproduct (a : Size B n 1 u) (b : Size B k x v') :
    Size B (n+k) x (u*v') := by
  have d := a.mul b
  rw [Semiring.one_mul] at d
  exact d

theorem Size.realWeight (p : 0≤x) : Size B 0 x (real x) := by
  unfold Size
  rw [magReal p,Semiring.pow_zero,Semiring.one_mul]
  exact le_refl _

theorem squareEnvelope (p : 32≤B) (nn : 0≤T) (a : 0≤x) (_h : 0≤y)
    (k : x≤y+2*B^2*E) (r : E^2≤2*T) :
    x*x ≤ B^5*(2*y^2+T) := by
  have l := Count.product a a k k
  have v := sq_nonneg (a:=y-2*B^2*E)
  have w := mul_le_mul_of_nonneg_left r (sq_nonneg (a:=B^2))
  have d := mul_le_mul_of_nonneg_right (show 16≤B by grind) (mul_nonneg (sq_nonneg (a:=B^2)) nn)
  have e := High.pow_mono (show 1≤B by grind) (show 0≤5 by omega)
  rw [Semiring.pow_zero] at e
  have b := mul_le_mul_of_nonneg_right e (sq_nonneg (a:=y))
  grind

/-- D is (1+(z-s)tᵢ)⁻¹, F is its denominator, R₀ is S'(s)-tᵢS(s).
    The two remainder estimates come from integrating S'' once and
    twice, respectively. -/
structure Remainder (B E T R₀ : R) (z : C R) : Prop where
  data : ∃ (a b f : C R) (t : R), mag a≤B*E ∧ mag b≤B*E ∧ mag f≤B ∧
    0≤t ∧ t≤B ∧ z=real R₀+a*f+b*real t
  comparison : E^2 ≤ 2*T

theorem Remainder.bound (h : Remainder B E T x u) (p : 32≤B) (q : 0≤T) :
    Size B 5 (2*x^2+T) (u*u) := by
  obtain ⟨a,b,f,t,ha,hb,hf,nt,ht,eq⟩ := h.data
  rw [eq]
  have l := magAdd (real x) (a*f)
  have r := magAdd (real x+a*f) (b*real t)
  rw [magMul] at l
  rw [magMul,magReal nt] at r
  have := Count.product (magNN _) (magNN _) ha hf
  have := Count.product (magNN _) nt hb ht
  unfold Size
  rw [magMul]
  have v : mag (real x)^2=x^2 := by rw [magSq]; simp; grind
  rw [←v]
  exact squareEnvelope p q (magNN _) (magNN _) (by grind) h.comparison

#print axioms Remainder.bound

end Witness
