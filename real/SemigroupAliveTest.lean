import SemigroupAtClock
import SemigroupHistoryPayoff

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

def living (a:X) (n:ℕ) (x:X) := min 1 ((n:ℝ)*dist x a)

theorem livingCont (a:X) (n:ℕ) : Continuous (living a n) :=
  continuous_const.min (continuous_const.mul (continuous_id.dist continuous_const))

theorem livingBound (a:X) (n:ℕ) (x:X) : ‖living a n x‖≤1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤living a n x from le_min zero_le_one
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg))]
  exact min_le_left _ _

theorem livingLimit (a x:X) :
    Tendsto (fun n=>living a n x) atTop (𝓝 (if x=a then 0 else 1)) := by
  apply tendsto_const_nhds.congr'
  by_cases d:x=a
  · simp [d,living]
  have k:0<dist x a:=dist_pos.mpr d
  obtain ⟨n,h⟩:=exists_nat_gt (1/dist x a)
  filter_upwards [eventually_ge_atTop n] with m u
  have y:=((div_lt_iff₀ k).mp (h.trans_le (Nat.cast_le.mpr u))).le
  rw [if_neg d,living,min_eq_left y]

theorem Kernels.living (p:Kernels Q K a) (h:AliveMass K q a) (i:0≤t) (x:X) :
    Tendsto (fun n=>Q t (living a n) x) atTop (𝓝 (q t x)) := by
  letI: IsMarkovKernel (K t):=(p.measures _ i).toIsMarkovKernel
  rw [h _ i,←integral_indicator_one (measurableSet_singleton _).compl]
  simp_rw [←(p.measures _ i).integral _ _ (livingCont a _)]
  apply tendsto_integral_of_dominated_convergence (fun _=>1)
    (fun n=>(livingCont _ _).measurable.aestronglyMeasurable)
    (integrable_const _) (fun _=>ae_of_all _ (livingBound a _))
  filter_upwards with y
  simpa [Set.indicator] using livingLimit a y

theorem Tested.alive (j:Tested π Z Q) (p:Kernels Q K a) (h:AliveMass K q a)
    (l:Absorbed π Z τ K a x) (i:0≤s) (k:s≤b) (d:Continuous F) (w:Uses G s F) :
    (∫ ω,F (bundle Z ω)*(if b<τ ω then (1:ℝ) else 0) ∂π)=
       ∫ ω,F (bundle Z ω)*q (b-s) (Z s ω) ∂π := by
  let B (ω:Ω):=F (bundle Z ω)
  have y:=w.measurable d l.coordinates x
  have z:=w.integrable (π:=π) d l.coordinates x
  have u:=sub_nonneg.mpr k
  have v: Tendsto (fun n=>∫ ω,B ω*living a n (Z b ω) ∂π) atTop
      (𝓝 (∫ ω,B ω*(if b<τ ω then (1:ℝ) else 0) ∂π)):=by
    apply tendsto_integral_of_dominated_convergence (fun ω=>‖B ω‖)
      (fun n=>(y.mul ((livingCont _ _).measurable.comp (l.coordinates _))).aestronglyMeasurable) z.norm
    · intro n
      filter_upwards with ω
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (livingBound _ _ _)
    filter_upwards with ω
    rw [show (if b<τ ω then (1:ℝ) else 0)=(if Z b ω=a then 0 else 1)
      by rw [←l.atTime (i.trans k)];split <;> grind]
    exact tendsto_const_nhds.mul (livingLimit _ _)
  have v₀: Tendsto (fun n=>∫ ω,B ω*Q (b-s) (living a n) (Z s ω) ∂π) atTop
      (𝓝 (∫ ω,B ω*q (b-s) (Z s ω) ∂π)):=by
    apply tendsto_integral_of_dominated_convergence (fun ω=>‖B ω‖)
      (fun n=>(y.mul (((p.op _ u).continuous _ (livingCont _ _)).measurable.comp
        (l.coordinates _))).aestronglyMeasurable) z.norm
    · intro n
      filter_upwards with ω
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (p.bound (livingCont _ _) (livingBound _ _) u _)
    exact ae_of_all _ (fun _=>tendsto_const_nhds.mul (p.living h u _))
  exact tendsto_nhds_unique (v.congr' (Eventually.of_forall
    (fun n=>j _ _ i k G _ d w _ (livingCont a n)))) v₀

#print axioms Tested.alive

end RealRestart.Transition

