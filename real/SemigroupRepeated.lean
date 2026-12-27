import SemigroupCompletion
import SemigroupRegeneration
import SemigroupTransport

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

/-- Each finite approximation has the full reset law. At the end of its
    sampled instructions it uses an independent continuation from launch. -/
theorem repeated (p:Splicing π ν Z Y τ σ Q R q K H a o o S T u v r)
    (l:IndependentAttempts r π μ d) (g:RegularProcess μ A α R H a o T v)
    (w:∀t:ℝ,0≤t → (H t o).real ({a}ᶜ)=T t)
    (c:Stopped.Decay T) (y:Stopped.Lifetime T v) (n:ℕ) :
    RegularProcess μ (attempts Z τ d A n) (attemptTime τ d α n) R H a o T v := by
  induction n with
  | zero=>exact g
  | succ n ih=>
    have p':Splicing π μ Z (attempts Z τ d A n) τ (attemptTime τ d α n)
        Q R q K H a o o S T u v r:=
      ⟨p.base,ih,p.unreset,p.reset,p.pair,p.alive,p.positive⟩
    letI:=trialProbability p.positive π μ
    exact (p'.regular w c y).pullback p.reset (l.splitLaw p.positive)

end Splicing

def withSeed (d:E→ℝ×Ω×E) (w:E×Λ) :=
  ((d w.1).1,(d w.1).2.1,((d w.1).2.2,w.2))

theorem IndependentAttempts.withSeed (j:IndependentAttempts r π μ d) (_i:0<r)
    (ν:Measure Λ) [IsProbabilityMeasure ν] :
    IndependentAttempts r π (μ.prod ν) (Transition.withSeed d) := by
  have h:=MeasurePreserving.prod j (MeasurePreserving.id ν)
  exact (measurePreserving_prodAssoc _ _ _).comp h

theorem Splicing.seeded (p:Splicing π ν Z Y τ σ Q R q K H a o o S T u v r)
    (l:IndependentAttempts r π μ d) (w:∀t:ℝ,0≤t → (H t o).real ({a}ᶜ)=T t)
    (c:Stopped.Decay T) (y:Stopped.Lifetime T v) (n:ℕ) :
    RegularProcess (μ.prod ν)
      (attempts Z τ (withSeed d) (fun t=>Y t ∘ Prod.snd) n)
      (attemptTime τ (withSeed d) (σ ∘ Prod.snd) n) R H a o T v :=
  p.repeated (l.withSeed p.positive ν)
    (p.launch.pullback p.reset measurePreserving_snd) w c y n

#print axioms Splicing.seeded

end RealRestart.Transition

