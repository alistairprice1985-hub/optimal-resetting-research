import CoreTailLayout
import CoreTailLarge
import GapLower
import GapAtRate

/-!
Transfer the physical contact to the finite exponential-polynomial
language. The number of sites of the competing layout is unrestricted.
-/
noncomputable section
open Finset Real ResetSpanCheck ResetSpanCheck.CoreTail
namespace BrownianSpan.Layout

variable {n m : ℕ} (d : Layout n) {ν σ a B : ℝ}

theorem flatMiss (pos : 0 < ν) (he : d.time 1 = 1/ν^2) (hm : 0 < m)
    (flat : d.Flat m) : Van (miss (ν^2) (F d.tailSites d.weights)) 1 (2*m-1) := by
  have h : ∀ j < 2*m, iteratedDeriv j (d.excess (1/ν^2)) 1 = 0 := by
    intro j hj
    cases j with
    | zero => simp [excess,he]
    | succ j =>
      unfold excess
      rw [iteratedDeriv_const_add (Nat.succ_pos _),flat _ (Nat.succ_pos _) hj]
  have vanish := d.excessJets pos zero_lt_one h
  have eq : miss (ν^2) (F d.tailSites d.weights) =
      ((fun t : ℝ => -t) * d.delta ν) := by
    rw [d.asTransform]
    funext t
    rw [miss, Pi.mul_apply,delta]
    linarith only [d.defectOne ν t]
  rw [eq]
  intro j hj
  have sd : ContDiffAt ℝ j (fun t : ℝ => -t) 1 := contDiffAt_id.neg
  rw [iteratedDeriv_mul sd (d.smoothDelta ν j)]
  exact sum_eq_zero (fun i _ => by rw [vanish _ (by omega : j-i < 2*m),mul_zero])

theorem globalBound (pos : 0 < ν)
    (opt : ∀ q : ℝ, 0 < q → 1/ν^2 ≤ d.time q) :
    ∀ q : ℝ, 0 < q → (ν^2+q^2)*d.transform q ≤ ν^2 := by
  intro q hq
  have tp := mul_pos (pow_pos hq 2) (d.transformPos d.hasSite q)
  have h := opt q hq
  rw [time,div_le_div_iff₀ (pow_pos pos 2) tp] at h
  linarith only [h]

#print axioms flatMiss
end BrownianSpan.Layout
