import CoreIntegralProbe
import CoreTailLayout

/-!
Endpoint variations for the physical time. The cumulative estimate
uses the scale alternatives of CoreTailLayout.
-/
noncomputable section
open Set Polynomial Real Filter Topology
namespace BrownianSpan.Layout
open BrownianSpan.Obstruction
variable {n m : ℕ} {d : Layout n} {a B s c b : ℝ} {P : ℝ[X]}

theorem Pair.endpoint (e : d.Pair s c m)
    (hd : P.natDegree+1 < 2*m)
    (ha : 0 < a) (lo : ∀ i, a ≤ d.x i)
    (hu : probe s b P a = 1)
    (hc : ConvexOn ℝ (Icc 0 a) (fun x => 1 - probe s b P x))
    (pos : ∀ t, a ≤ t → 0 ≤ probe s b P t)
    (inter : ∀ i, probe s b P (d.x i) = 1)
    (cdf : ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2)) :
    0 < a^3/(6*(d.meanSite-a/2)) ∧
    a^3/(6*(d.meanSite-a/2)) ≤
       c * ∑ i, d.p i * (d.x i * deriv (fun t => 1-probe s b P t) (d.x i)) := by
  let Q := P - derivative P
  have hz : Q.natDegree+1 < 2*m := by
    have u : Q.natDegree ≤ P.natDegree :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_derivative_le P).trans (Nat.sub_le _ _)))
    omega
  have eq : deriv (fun t => 1 - probe s b P t) = probe s (s*b) Q :=
    funext fun x => (gapDeriv b P s x).deriv
  rw [eq]
  refine d.obstruction ha lo cdf hu (probeContinuous b P s) hc pos inter ?_
    (probeMulZero b P e.sp) (e.probeTest b P (by omega)) (e.probeMulTest b P hd)
    (e.probeMulTest (s*b) Q hz)
  intro x
  convert (hasDerivAt_id' x).mul (probeDeriv b P s x) using 1
  unfold Q
  ring

theorem Pair.noBalance (e : d.Pair s c m) (hd : P.natDegree+1 < 2*m)
    (ha : 0 < a) (lo : ∀ i, a ≤ d.x i)
    (hu : probe s b P a = 1)
    (hc : ConvexOn ℝ (Icc 0 a) (fun x => 1 - probe s b P x))
    (pos : ∀ t, a ≤ t → 0 ≤ probe s b P t)
    (inter : ∀ i, probe s b P (d.x i) = 1)
    (top : ∀ i, d.x i ≤ B)
    (bounds : 10*B ≤ 37*a ∨ ∃ ν k : ℝ, 0 < ν ∧
      (∀ q : ℝ, 0 < q → (ν^2+q^2)*d.transform q ≤ ν^2) ∧
      exp 1 * ν / 2 ≤ k ∧ ResetSpanCheck.CoreTail.Rows (k*B) (k*a)) :
    0 < ∑ i, d.p i * (d.x i * deriv (fun t => 1-probe s b P t) (d.x i)) := by
  obtain ⟨l,u⟩ := e.endpoint hd ha lo hu hc pos inter (d.tailCDF ha top bounds)
  have p : 0 < c := e.fast ▸ d.timePositive
  exact pos_of_mul_pos_right (l.trans_le u) p.le

#print axioms Pair.endpoint
#print axioms Pair.noBalance
end BrownianSpan.Layout
