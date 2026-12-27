import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open Filter Topology
/-- The probability of missing a specified point is the supremum over
    continuous tests bounded by one and vanishing at that point. -/
theorem outside (μ:Measure X) [IsProbabilityMeasure μ] (a:X) (z:ℝ) :
    μ.real ({a}ᶜ) ≤ z ↔
    ∀ f:X→ℝ,Continuous f → f a=0 → (∀ y,0≤f y) → (∀ y,f y≤1) → (∫ y,f y ∂μ)≤z := by
  have v : MeasurableSet ({a}ᶜ) := (measurableSet_singleton _).compl
  constructor
  · intro k f h q _ u
    have l : f≤({a}ᶜ : Set X).indicator 1 := by
      intro y
      by_cases b:y=a
      · subst y;simp [q]
      rw [Set.indicator_of_mem (show y∈({a}ᶜ : Set X) by simpa using b)]
      exact u y
    have w: Integrable (({a}ᶜ : Set X).indicator (1:X→ℝ)) μ :=
      (integrable_const (1:ℝ)).indicator v
    have g:=integral_mono (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) w l
    rw [integral_indicator_one v] at g
    exact g.trans k
  intro k
  let δ:ℕ→ℝ:=fun n=>1/(n+1:ℝ)
  have hp:∀ n,0<δ n:=fun _=>Nat.one_div_pos_of_nat
  have ht:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have m:=tendsto_integral_thickenedIndicator_of_isClosed μ (isClosed_singleton (x:=a)) hp ht
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _)]
  apply le_of_tendsto (tendsto_const_nhds.sub m)
  apply Eventually.of_forall
  intro n
  let g:X→ℝ:=fun y=>thickenedIndicator (hp n) {a} y
  have h:Continuous g:=NNReal.continuous_coe.comp (thickenedIndicator (hp n) {a}).continuous
  have f:Continuous (fun y=>1-g y):=continuous_const.sub h
  have w (y:X):0≤g y:=NNReal.coe_nonneg _
  have u (y:X):g y≤1:=thickenedIndicator_le_one (hp n) {a} y
  have i:g a=1:=by unfold g;rw [thickenedIndicator_one _ _ (Set.mem_singleton _),NNReal.coe_one]
  have l:=k _ f (by rw [i];exact sub_self _) (fun y=>sub_nonneg.mpr (u y))
    (fun y=>sub_le_self _ (w y))
  rw [integral_sub (integrable_const _)
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const,probReal_univ,one_smul] at l
  exact l
#print axioms outside

end RealRestart.Transition

