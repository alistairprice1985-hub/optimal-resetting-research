import SemigroupJointRates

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

/-- At rate zero retain the first path and ignore its exponential clock. -/
def coupled (Z:ℝ→Ω→X) (τ:Ω→ℝ) (d:E→ℝ×Ω×E) (r:ℝ) :=
  if 0<r then replay Z τ (atRate d r) else raw Z d

def totalTime (τ:Ω→ℝ) (d:E→ℝ×Ω×E) (r:ℝ) :=
  if 0<r then replayTime τ (atRate d r) else rawTime τ d

def rings (τ:Ω→ℝ) (d:E→ℝ×Ω×E) (r:ℝ) (e:E) :=
  if 0<r then resetNumber d τ e r else 0

theorem IndependentAttempts.firstLaw (j:IndependentAttempts 1 π μ d) :
    MeasurePreserving (fun e=>(d e).2.1) μ π := by
  letI:=isProbabilityMeasure_expMeasure zero_lt_one
  have b:MeasurePreserving Prod.fst (((expMeasure 1).prod π).prod μ)
    ((expMeasure 1).prod π):=measurePreserving_fst
  have c:MeasurePreserving Prod.snd ((expMeasure 1).prod π) π:=measurePreserving_snd
  exact c.comp (b.comp j)

structure CommonPath (d:E→ℝ×Ω×E) (Z:ℝ→Ω→X) (τ:Ω→ℝ) : Prop where
  position : Measurable (fun w:ℝ×ℝ×E=>coupled Z τ d w.2.1 (max w.1 0) w.2.2)
  lifetime : Measurable (fun w:ℝ×E=>totalTime τ d w.1 w.2)
  count : Measurable (fun w:ℝ×E=>rings τ d w.1 w.2)

theorem commonPath (k:Measurable d) (l:RegularProcess π Z τ Q K a o S z) :
    CommonPath d Z τ := by
  have j:=jointMeasurable k l
  have y:=measurableAtPositiveTime l.coordinates l.regular
  refine ⟨?_,?_,?_⟩
  · simp only [coupled,ite_apply]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst)
      j.position (y.comp (measurable_fst.prodMk (k.snd.fst.comp measurable_snd.snd)))
  · simp only [totalTime,ite_apply]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      j.lifetime (l.toAbsorbed.measurable.comp (k.snd.fst.comp measurable_snd))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    j.count measurable_const

theorem JointTrace.zeroStable {e:E} (p:JointTrace d τ e) (Z:ℝ→Ω→X) :
    ∀ᶠ r in 𝓝 (0:ℝ),rings τ d r e=0 ∧ totalTime τ d r e=rawTime τ d e ∧
      ∀t,coupled Z τ d r t e=raw Z d t e := by
  have y:0*duration d τ e 0<threshold d e 0:=by rw [zero_mul];exact p.positive 0
  have v:∀ᶠ r in 𝓝 (0:ℝ),r*duration d τ e 0<threshold d e 0:=
    (continuous_id.mul (continuous_const (y:=duration d τ e 0))).continuousAt (gt_mem_nhds y)
  filter_upwards [v] with r h
  by_cases i:0<r
  · have f:FirstWin d τ e r 0:=⟨h.le,fun k a=>by omega⟩
    have j:¬ringTime (atRate d r e).1<τ (atRate d r e).2.1:=by
      rw [p.positive.head i,not_lt,le_div_iff₀ i,mul_comm]
      exact h.le
    have w:=replayStep Z (p.finite r i)
    simp only [rings,coupled,totalTime,if_pos i]
    refine ⟨(p.first r i).unique f,?_,?_⟩
    · rw [w.2,spliceTime,if_neg j]
      rfl
    intro t
    rw [w.1,splice,slice,if_neg (fun a=>j a.1)]
    rfl
  simp [rings,totalTime,coupled,i]

#print axioms JointTrace.zeroStable
#print axioms commonPath

end RealRestart.Transition

