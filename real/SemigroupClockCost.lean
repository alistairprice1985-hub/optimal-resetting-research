import SemigroupClockIntegral
import SemigroupTrialSuccess

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open Filter Topology ProbabilityTheory
open scoped Classical
variable {Ω Λ:Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
variable {π:Measure Ω} [IsProbabilityMeasure π] {ν:Measure Λ} [IsProbabilityMeasure ν]
variable {Z:ℝ→Ω→X} {Y:ℝ→Λ→X} {τ:Ω→ℝ} {σ:Λ→ℝ}
variable {K H:ℝ→Kernel X X} {Q R:ℝ→(X→ℝ)→X→ℝ} {q:ℝ→X→ℝ}
variable {r b s t u v z:ℝ} {a o x:X} {G:Finset ℝ} {F:Records X→ℝ}
variable {S T:ℝ→ℝ}

theorem expNoAtoms (r:ℝ) : NoAtoms (expMeasure r) := by
  unfold expMeasure gammaMeasure
  infer_instance

def costIntegral (r t z:ℝ) (b:ℝ) := -Real.exp (-r*b)*(1+r*(b+z)-r*t)

theorem costDerivative (r t z b:ℝ) :
    HasDerivAt (costIntegral r t z)
      (Real.exp (-r*b)*r*(r*(b+z)-r*t)) b := by
  have e:HasDerivAt (fun x:ℝ=>Real.exp (-r*x)) (Real.exp (-r*b)*(-r)) b:=by
    simpa using ((hasDerivAt_id' b).const_mul (-r)).exp
  have m:HasDerivAt (fun x:ℝ=>1+r*(x+z)-r*t) r b:=by
    simpa using ((((hasDerivAt_id' b).add_const z).const_mul r).const_add 1).sub_const (r*t)
  unfold costIntegral
  convert e.neg.mul m using 1
  simp only [Pi.neg_apply]
  grind

/-- Average a single attempt over the independent exponential clock,
    given a fixed no-reset lifetime and expected continuation time. -/
theorem clockCost (i:0<r) (h:0≤t) (z:ℝ) :
    r*(∫ b,if ringTime b<t then ringTime b+z else t ∂expMeasure r)=
      (1+r*z)*(1-Real.exp (-r*t)) := by
  letI:=isProbabilityMeasure_expMeasure i
  letI:=expNoAtoms r
  let f (b:ℝ):=r*(b+z)-r*t
  have m:Continuous f:=(continuous_const.mul (continuous_id.add continuous_const)).sub continuous_const
  have y:IntegrableOn f (Ioc 0 t) (expMeasure r):=
    m.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have u:(fun b=>r*(if ringTime b<t then ringTime b+z else t)) =ᵐ[expMeasure r]
      (fun b=>r*t+(Ioc 0 t).indicator f b):=by
    filter_upwards [expPositive i,(expMeasure r).ae_ne t] with b p k
    rw [ringTime,if_pos p]
    by_cases d:b<t
    · rw [if_pos d,Set.indicator_of_mem (show b∈Ioc 0 t from ⟨p,d.le⟩)]
      unfold f
      grind
    rw [if_neg d,Set.indicator_of_notMem (show b∉Ioc 0 t from fun g=>d (lt_of_le_of_ne g.2 k)),
      add_zero]
  have v:Continuous (fun b:ℝ=>Real.exp (-r*b)*r*f b):=
    ((continuous_const.mul continuous_id).rexp.mul continuous_const).mul m
  rw [←integral_const_mul,integral_congr_ae u,integral_add (integrable_const _)
    (y.integrable_indicator measurableSet_Ioc),integral_const,probReal_univ,one_smul,
    integral_indicator measurableSet_Ioc,expDensityIoc i le_rfl,←intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=costIntegral r t z)
      (fun b _=>costDerivative r t z b) (v.intervalIntegrable _ _)]
  simp only [costIntegral,mul_zero,Real.exp_zero]
  grind

#print axioms clockCost

end RealRestart.Transition

