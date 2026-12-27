import CorrectRegime
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y A B P D H g ξ : R}

theorem pow4 (p : 0 ≤ x) (h : x≤y) : x^4 ≤ y^4 := by
  have q : 0 ≤ y := le_trans p h
  have i := YLow.product p p h h
  have := YLow.product (mul_nonneg p p) (mul_nonneg p p) i i
  grind

theorem normalized (bp : 0 < B) (p : B*P=1) (hp : 0 ≤ H) (h : 8*H ≤ 3*x)
    (k : 0 < A) (v : y ≤ A*B*H^4) : 4096*P*y ≤ 81*A*x^4 := by
  have pp : 0 < P := (mul_lt_mul_iff_of_pos_left bp).mp (by rw [p]; grind)
  have a := mul_le_mul_of_nonneg_left v (le_of_lt pp)
  rw [show P*(A*B*H^4)=B*P*(A*H^4) by grind,p] at a
  have := mul_le_mul_of_nonneg_left (pow4 (show 0 ≤ 8*H by grind) h) (le_of_lt k)
  grind

namespace Regime
variable (r : Regime R)

theorem correction (hc : CompleteUnit R) (p : r.B*P=1) :
    65536*P*r.D^2*r.g ≤ 81*r.Δ^4 ∧
    (Late (fun i => (r.f i).Zero) → 262144*P*r.D^2*r.g ≤ 243*r.Δ^4) := by
  obtain ⟨h,u,v,a,b⟩ := r.lower hc
  have j := normalized r.bp p u v (zero_lt_one (R:=R))
    (show 16*r.D^2*r.g ≤ 1*r.B*h^4 by grind)
  refine ⟨by grind,?_⟩
  intro e
  have := normalized r.bp p u v (show (0:R)<3 by grind) (b e)
  grind

theorem midpoint (hc : CompleteUnit R) (p : r.B*P=1) (side : 16*P=ξ ∨ 8*P=ξ)
    (d : 1 ≤ 6*r.D) (g : 1 ≤ 320*r.g) :
    16*ξ ≤ 3645*r.Δ^4 ∧ (Late (fun i => (r.f i).Zero) → 64*ξ ≤ 10935*r.Δ^4) := by
  have pp : 0 < P := (mul_lt_mul_iff_of_pos_left r.bp).mp (by rw [p]; grind)
  have e := YLow.product zero_le_one zero_le_one d d
  have j := YLow.product zero_le_one zero_le_one (show 1 ≤ 36*r.D^2 by grind) g
  have l := mul_le_mul_of_nonneg_left j (le_of_lt pp)
  obtain ⟨u,v⟩ := r.correction hc p
  refine ⟨?_,?_⟩
  · rcases side with a|a <;> grind
  intro z
  have := v z
  rcases side with a|a <;> grind
#print axioms correction
#print axioms midpoint
end Regime
end Correct
