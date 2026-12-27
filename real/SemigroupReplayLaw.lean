import SemigroupRepeated
import SemigroupTapeVisits
import SemigroupLimitHistory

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

namespace Splicing
variable (p:Splicing π ν Z Y τ σ Q R q K H a o o S T u v r)
    (l:IndependentAttempts r π μ d)
include p l

/-- Stabilization over the entire time axis, independent of the seed. -/
theorem stabilizes :
    Stabilizes (μ.prod ν) (attempts Z τ (withSeed d) (fun t=>Y t ∘ Prod.snd))
      (fun t=>replay Z τ d t ∘ Prod.fst) := by
  have m:MeasurePreserving Prod.fst (μ.prod ν) μ:=measurePreserving_fst
  filter_upwards [m.quasiMeasurePreserving.tendsto_ae.eventually
    (l.finite p.positive p.base.toAbsorbed.measurable)] with z w
  filter_upwards [eventually_ge_atTop (runCount d τ z.1)] with n i
  intro t
  exact (replayAgrees (p:=Prod.fst) (d':=withSeed d) (fun _=>rfl) z w i t).symm

theorem replayTests (w:∀t:ℝ,0≤t → (H t o).real ({a}ᶜ)=T t)
    (c:Stopped.Decay T) (y:Stopped.Lifetime T v) :
    Tested μ (replay Z τ d) R := by
  have e:=p.seeded l w c y
  have m:MeasurePreserving Prod.fst (μ.prod ν) μ:=measurePreserving_fst
  exact (testTransport p.reset m (replayMeasurable l.measurable p.base)).mp
    ((p.stabilizes l).tests p.reset (fun n=>(e n).coordinates) (fun n=>(e n).tests))

theorem replayRegular (w:∀t:ℝ,0≤t → (H t o).real ({a}ᶜ)=T t)
    (c:Stopped.Decay T) (y:Stopped.Lifetime T v) :
    RegularProcess μ (replay Z τ d) (replayTime τ d) R H a o T v := by
  have k:=p.replayTests l w c y
  have m:=replayMeasurable l.measurable p.base
  have h:=replayInitial d τ p.base.initial
  have j:Absorbed μ (replay Z τ d) (replayTime τ d) H a o:=
    ⟨m,fun _ i=>k.marginal p.reset h m i,replayVisits p.base.toAbsorbed d⟩
  obtain ⟨i,b⟩:=j.mean w c y
  exact ⟨⟨j,h,k.markov p.reset m,j.hasTail w,i,b⟩,
    replayCadlag d τ p.base.regular,k⟩

end Splicing

#print axioms Splicing.replayRegular

end RealRestart.Transition

