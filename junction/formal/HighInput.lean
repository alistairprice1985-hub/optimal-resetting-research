import HighCount
import HighLog
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

variable {v : Nat → R} {f : Nat → R → R} {F : R → R}

theorem coefficientOne (v : Nat → R) (n : Nat) : coef v 0 n 1 = Moments.partialSum v n := by
  have c : ∀ k, coef v 0 k 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [coef,ih]; unfold factor; grind
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coef,ih,c,Moments.partialSum]; unfold factor; grind

/-- f represents W₀ normalized at zero, F the logarithmic slope.
    The trace bound is reduced to its first Taylor coefficient. -/
theorem spectrumOfProduct (h : ∀ i, 0 < v i)
    (three : ∀ i, i < 3 → 1 ≤ 384*v i)
    (e : Expansion (coef v) f) (trace : f 1 0 ≤ K)
    (slope : ∀ r, 0 ≤ r → F r*f 0 r = r*f 1 r) :
    Spectrum K v F := by
  refine ⟨h,?_,three,?_⟩
  · intro n
    rw [←coefficientOne]
    exact le_trans ((e 0 (le_refl _) 1).1 n) trace
  intro r hr
  have nn : ∀ i, 0 ≤ v i := fun i => by have := h i; grind
  by_cases p : 0 < r
  · exact slopeSum nn p e (slope _ hr)
  have z : r=0 := by grind
  subst r
  have pos : 0 < f 0 0 := lt_of_lt_of_le zero_lt_one ((e 0 hr 0).1 0)
  have l := slope 0 hr
  have fz : F 0 = 0 := by
    by_cases k : F 0 < 0
    · have := mul_lt_mul_of_pos_right k pos; grind
    by_cases k' : 0 < F 0
    · have := mul_pos k' pos; grind
    grind
  rw [fz]
  refine ⟨?_,fun _ hc => hc 0⟩
  intro n
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have := (unit (show (0:R) ≤ 0 by grind) (nn n)).2.2
    rw [Moments.partialSum]
    grind

#print axioms spectrumOfProduct

end High
