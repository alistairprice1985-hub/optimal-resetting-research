import SemigroupRateSpace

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

theorem measurableAtPositiveTime (m:∀ t,Measurable (Z t))
    (y:∀ω,Cadlag (fun t=>Z t ω)) :
    Measurable (fun w:ℝ×Ω=>Z (max w.1 0) w.2) := by
  let F (t:ℝ) (w:ℝ×Ω):=Z t w.2
  let u (w:ℝ×Ω):=max w.1 0
  have c (n:ℕ):Measurable (fun w=>F (min n (u w)) w):=
    measurableEval (F:=F) (u:=u) (measurable_fst.max measurable_const) (fun _=>le_max_right _ _)
      (fun _ _ _=>(m _).comp measurable_snd) (fun _=>y _) (Nat.cast_nonneg _)
  apply measurable_of_tendsto_metrizable' (f:=fun n w=>F (min (n:ℕ) (u w)) w) atTop c
  rw [tendsto_pi_nhds]
  intro w
  apply tendsto_const_nhds.congr'
  obtain ⟨n,g⟩:=exists_nat_ge (u w)
  filter_upwards [eventually_ge_atTop n] with k i
  rw [min_eq_right (g.trans (Nat.cast_le.mpr i))]

theorem replayTimeMeasurable (k:Measurable d) (l:RegularProcess π Z τ Q K a o S z) :
    Measurable (replayTime τ d) := by
  apply measurable_of_Iic
  intro t
  have h:replayTime τ d ⁻¹' Iic t={e:E|0≤t ∧ replay Z τ d t e=a}:=by
    ext e
    exact (Set.ext_iff.mp (replayVisits l.toAbsorbed d e) t).symm
  rw [h]
  by_cases i:0≤t
  · simp only [i,true_and]
    exact (replayMeasurable k l _) (measurableSet_singleton _)
  simp [i]

/-- Measurability of the entire experiment as a function of the rate,
    time and independent input, with time projected onto [0,∞). -/
structure JointMeasurable (d:E→ℝ×Ω×E) (Z:ℝ→Ω→X) (τ:Ω→ℝ) : Prop where
  position : Measurable (fun w:ℝ×ℝ×E=>replay Z τ (atRate d w.2.1) (max w.1 0) w.2.2)
  lifetime : Measurable (fun w:ℝ×E=>elapsed d τ w.2 w.1)
  count : Measurable (fun w:ℝ×E=>resetNumber d τ w.2 w.1)

theorem jointMeasurable (k:Measurable d) (l:RegularProcess π Z τ Q K a o S z) :
    JointMeasurable d Z τ := by
  have u:=keepMeasurable k
  have m:=measurableAtPositiveTime (replayMeasurable u l) (replayCadlag _ _ l.regular)
  have t:=replayTimeMeasurable u l
  have b:=resetsMeasurable u l.toAbsorbed.measurable
  refine ⟨?_,?_,?_⟩
  · convert m using 1
    funext w
    exact (keepPath _ _ _ _ _ _).symm
  · convert t using 1
    funext w
    exact (keepTime _ _ _ _).symm
  convert b using 1
  funext w
  exact congrArg (·-1) (keepCount _ _ _ _).symm

#print axioms jointMeasurable

end RealRestart.Transition

