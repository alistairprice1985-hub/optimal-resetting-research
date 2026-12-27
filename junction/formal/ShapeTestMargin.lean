import ShapeTestBounds
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short Coexist
namespace ShapeTest
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r p a h q μ B d T L y x k c t : R}
variable {W M U : Jet R} {θ ε ζ : R}

theorem square (b : 0 < W.v) (l : 0 < U.v) (s : Tail U) :
    W.v*W.dd*U.v ≤ twist W (times W U) := by
  have u := mul_le_mul_of_nonneg_left s.moment (mul_nonneg (le_of_lt b) (le_of_lt b))
  have v := sq_nonneg (a:=W.d*U.v+W.v*U.d)
  apply YLow.cancel l
  simp only [twist,times]
  grind

/-- Absolute errors of the first two derivatives of θ M relative to W U. -/
structure Close (θ ε : R) (W U M : Jet R) : Prop where
  lower : -ε ≤ θ*M.d-(times W U).d
  upper : θ*M.d-(times W U).d ≤ ε
  second : -ε ≤ θ*M.dd-(times W U).dd

theorem keep (b : 0 < W.v) (u : 0 ≤ W.d) (l : 0 < U.v) (s : Tail U) (hp : 0 < θ)
    (err : Close θ ε W U M) (small : (W.v+2*W.d)*ε < W.v*W.dd*U.v) :
    0 < twist W M := by
  have g := square b l s
  have a := mul_le_mul_of_nonneg_left err.lower u
  have c := mul_le_mul_of_nonneg_left err.second (le_of_lt b)
  apply (mul_lt_mul_iff_of_pos_left hp).mp
  unfold twist at *
  grind

theorem margin (bp : 0 < B) (qp : 0 ≤ q) (dp : 0 < d)
    (hd : (p-a)*d ≤ 2*ζ) (bound : q ≤ B*(1-3*ζ))
    (small : μ*p*(1+q*d)<B*ζ) :
    ∃ k : R, 0 < k ∧ (μ*p+k)*(1+q*d) ≤ B*(1-(p-a)*d)-q := by
  have dpos : 0 < 1+q*d := by have := mul_nonneg qp (le_of_lt dp); grind
  have h := mul_le_mul_of_nonneg_left hd (le_of_lt bp)
  let v := B*ζ-μ*p*(1+q*d)
  refine ⟨v*(1+q*d)⁻¹,mul_pos (by unfold v; grind) (inv_pos_iff.mpr dpos),?_⟩
  have e := congrArg (v * ·) (Field.inv_mul_cancel (show 1+q*d ≠ 0 by grind))
  unfold v at *
  grind

theorem lowTest (v : Point μ B p q a r W.v c M.v)
    (pr : 0 ≤ r) (l : r ≤ d) (pp : 0 ≤ p) (qp : 0 ≤ q)
    (ap : 0 ≤ a) (ha : a ≤ p) (bp : 0 < B) (mp : 0 ≤ μ)
    (kp : 0 < k) (s : (μ*p+k)*(1+q*d) ≤ B*(1-(p-a)*d)-q) : c+μ+1+k*r ≤ M.v :=
  v.low pr pp qp ap ha bp mp l kp s

#print axioms keep
#print axioms margin
end ShapeTest
