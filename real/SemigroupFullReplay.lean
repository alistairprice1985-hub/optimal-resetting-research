import SemigroupRestartTransform
import SemigroupResetCount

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

variable {E D:Type} [MeasurableSpace E] [MeasurableSpace D]
variable {μ:Measure E} [IsProbabilityMeasure μ] {ρ:Measure D} [IsProbabilityMeasure ρ]
variable {A:ℝ→E→X} {B:ℝ→D→X} {α:E→ℝ} {β:D→ℝ}
variable {d:E→ℝ×Ω×E} {d':D→ℝ×Ω×D} {k n m:ℕ}

/-- Exact realization by repeated, independent no-reset attempts. The same
    no-reset law supplies the Laplace transform and the probability of each
    accepted reset. -/
structure FullReplay (r:ℝ) (π:Measure Ω) (Z:ℝ→Ω→X) (τ:Ω→ℝ)
    (μ:Measure E) (d:E→ℝ×Ω×E) (R:ℝ→(X→ℝ)→X→ℝ) (H:ℝ→Kernel X X)
    (a o:X) (T:ℝ→ℝ) (v:ℝ) : Prop where
  independent : IndependentAttempts r π μ d
  finite : ∀ᵐ e ∂μ,∃n,finished d τ n e
  law : Diffusion μ (replay Z τ d) (replayTime τ d) R H a o T v r o
  transform : hittingTransform π τ r=(1+r*v)⁻¹
  geometric : ∀ n:ℕ,μ.real {e|n≤resets d τ e}=(r*v/(1+r*v))^n
  integrable : Integrable (fun e=>(resets d τ e:ℝ)) μ
  mean : (∫ e,(resets d τ e:ℝ) ∂μ)=r*v

theorem Splicing.fullReplay (p:Splicing π ν Z Y τ σ Q R q K H a o o S T u v r)
    (l:IndependentAttempts r π μ d)
    (w:∀t:ℝ,0≤t → (H t o).real ({a}ᶜ)=T t)
    (c:Stopped.Decay T) (y:Stopped.Lifetime T v) (b:LocalDiffusion R r o) :
    FullReplay r π Z τ μ d R H a o T v := by
  have g:=p.replayRegular l w c y
  obtain ⟨t,j⟩:=p.launchTransform w c y
  have m:=p.base.toAbsorbed.measurable
  obtain ⟨k,e⟩:=l.mean p.positive m
  have h:=failureSmall p.positive π m
  refine ⟨l,l.finite p.positive m,g.diffusion p.reset b,t,fun n=>?_,k,?_⟩
  · rw [l.resets p.positive m,j]
  rw [e,div_eq_iff (sub_pos.mpr h).ne']
  have u:=p.transform w c y
  have a:=successChance (π:=π) p.positive m p.base.toAbsorbed.nonneg
  grind

theorem FullReplay.path (g:FullReplay r π Z τ μ d R H a o T v) :
    ∀ᵐ e ∂μ,(∀t,replay Z τ d t e=splice Z (replay Z τ d) τ t (d e)) ∧
    replayTime τ d e=spliceTime τ (replayTime τ d) (d e) :=
  g.finite.mono (fun _ k=>replayStep Z k)

/-- A deterministic time cost per accepted reset adds exactly h r times
    the mean moving time. -/
theorem FullReplay.overhead (g:FullReplay r π Z τ μ d R H a o T v) (h:ℝ) :
    Integrable (fun e=>replayTime τ d e+h*(resets d τ e:ℝ)) μ ∧
      (∫ e,replayTime τ d e+h*(resets d τ e:ℝ) ∂μ)=(1+h*r)*v := by
  have k:=g.law.integrable
  have w:=g.law.expectation
  rw [g.law.toAbsorbed.first] at k w
  refine ⟨k.add (g.integrable.const_mul h),?_⟩
  rw [integral_add k (g.integrable.const_mul h),integral_const_mul,w,g.mean]
  grind

#print axioms Splicing.fullReplay
#print axioms FullReplay.overhead

end RealRestart.Transition

