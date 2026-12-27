import CoreIntegralExact

/-! The normalized endpoint interpolation space and its derivative. -/
noncomputable section
open Set Polynomial Real Filter Topology
namespace BrownianSpan.Obstruction
variable {s : ℝ} (b : ℝ) (P : ℝ[X])

/-- Polynomial fast block and one slow exponential. -/
def probe (s b : ℝ) (P : ℝ[X]) (t : ℝ) := source P t + b*source 1 (s*t)

theorem probeDeriv (s x : ℝ) :
    HasDerivAt (probe s b P) (-probe s (s*b) (P-derivative P) x) x := by
  have d := (sourceDerivative 1 (s*x)).comp x ((hasDerivAt_id' x).const_mul s)
  convert (sourceDerivative P x).add (d.const_mul b) using 1
  simp only [probe,source,derivative_one,eval_sub,eval_zero,eval_one]
  ring

theorem gapDeriv (s x : ℝ) :
    HasDerivAt (fun t => 1-probe s b P t) (probe s (s*b) (P-derivative P) x) x := by
  simpa using (probeDeriv b P s x).const_sub 1

theorem probeContinuous (s : ℝ) : Continuous (probe s b P) :=
  continuous_iff_continuousAt.mpr fun x => (probeDeriv b P s x).continuousAt

theorem probeZero (hs : 0 < s) : Tendsto (probe s b P) atTop (𝓝 0) := by
  have e : Tendsto (fun t => source 1 (s*t)) atTop (𝓝 0) :=
    (sourceZero 1).comp (tendsto_id.const_mul_atTop hs)
  simpa only [mul_zero,add_zero] using (sourceZero P).add (e.const_mul b)

theorem probeMul (hs : 0 < s) :
    (fun t => t*probe s b P t) = fun t => source (X*P) t + (b/s)*source X (s*t) := by
  funext t
  simp only [probe,source,eval_mul,eval_X,eval_one]
  field_simp

theorem probeMulZero (hs : 0 < s) :
    Tendsto (fun t => t*probe s b P t) atTop (𝓝 0) := by
  rw [probeMul b P hs]
  have e : Tendsto (fun t => source X (s*t)) atTop (𝓝 0) :=
    (sourceZero X).comp (tendsto_id.const_mul_atTop hs)
  simpa only [mul_zero,add_zero] using (sourceZero (X*P)).add (e.const_mul (b/s))

end BrownianSpan.Obstruction

namespace BrownianSpan.Layout
open BrownianSpan.Obstruction
variable {n m : ℕ} (d : Layout n) {s c : ℝ}

/-- Orders at least two at the slow parameter and at least 2m at one. -/
structure Pair (s c : ℝ) (m : ℕ) : Prop where
  sp : 0 < s
  slow : d.time s = c
  still : deriv d.time s = 0
  fast : d.time 1 = c
  flat : d.Flat m

variable {d}

theorem Pair.fastTest (e : d.Pair s c m) (P : ℝ[X]) (hd : P.natDegree < 2*m) :
    d.ExactTest c (source P) := by
  have hc := e.fast ▸ d.timePositive
  simpa only [one_mul] using d.rateTest zero_lt_one hc e.fast e.flat P hd

theorem Pair.slowTest (e : d.Pair s c m) (P : ℝ[X]) (hd : P.natDegree < 2) :
    d.ExactTest c (fun t => source P (s*t)) := by
  have hc := e.fast ▸ d.timePositive
  apply d.rateTest (m:=1) e.sp hc e.slow _ P hd
  intro j hp hn
  rw [show j = 1 by omega,iteratedDeriv_one,e.still]

theorem Pair.probeTest (e : d.Pair s c m) (b : ℝ) (P : ℝ[X]) (hd : P.natDegree < 2*m) :
    d.ExactTest c (probe s b P) :=
  (e.fastTest P hd).add ((e.slowTest 1 (by simp)).const_mul b)

theorem Pair.probeMulTest (e : d.Pair s c m) (b : ℝ) (P : ℝ[X])
    (hd : P.natDegree+1 < 2*m) :
    d.ExactTest c (fun t => t*probe s b P t) := by
  rw [probeMul b P e.sp]
  have l : (X*P).natDegree < 2*m := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X]; omega
  exact (e.fastTest _ l).add ((e.slowTest X (by simp)).const_mul _)

#print axioms Pair.probeMulTest
end BrownianSpan.Layout
