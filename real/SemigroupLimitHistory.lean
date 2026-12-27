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

def Stabilizes (π:Measure Ω) (W:ℕ→ℝ→Ω→X) (Z:ℝ→Ω→X) :=
  ∀ᵐ ω ∂π,∀ᶠ n in atTop,∀ t,W n t ω=Z t ω

variable {W:ℕ→ℝ→Ω→X}
namespace Stabilizes
variable (v₀:Stabilizes π W Z)
include v₀

theorem expectation (h:∀n t,Measurable (W n t)) (e:Continuous F) (w:Uses G s F)
    (c:Continuous f) (a:X) (t:ℝ) :
    Tendsto (fun n=>∫ ω,F (bundle (W n) ω)*f (W n t ω) ∂π) atTop
      (𝓝 (∫ ω,F (bundle Z ω)*f (Z t ω) ∂π)) := by
  obtain ⟨M,d⟩:=isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨N,g⟩:=isCompact_univ.exists_bound_of_continuousOn e.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun _=>N*M)
    (fun n=>((w.measurable e (h n) a).mul
      (c.measurable.comp (h n t))).aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with ω
    rw [norm_mul]
    exact mul_le_mul (g _ (mem_univ _)) (d _ (mem_univ _)) (norm_nonneg _)
      ((norm_nonneg _).trans (g _ (mem_univ (bundle Z ω))))
  filter_upwards [v₀] with ω y
  apply tendsto_const_nhds.congr'
  filter_upwards [y] with n j
  have b:bundle Z ω=bundle (W n) ω:=funext (fun _=>(j _).symm)
  simp only [b,Function.comp_apply,j]

theorem tests (p:Kernels Q K a) (h:∀n t,Measurable (W n t)) (u:∀n,Tested π (W n) Q) :
    Tested π Z Q := by
  intro s t i j G F e w f c
  have d:=v₀.expectation h e w c a t
  have b:=v₀.expectation h e w ((p.op _ (sub_nonneg.mpr j)).continuous _ c) a s
  exact tendsto_nhds_unique (d.congr' (Eventually.of_forall
    (fun n=>u n _ _ i j G _ e w _ c))) b

end Stabilizes
#print axioms Stabilizes.tests

end RealRestart.Transition

