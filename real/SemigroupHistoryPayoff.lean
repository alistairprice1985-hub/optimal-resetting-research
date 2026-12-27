import SemigroupDiffusion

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

/-- A continuous cylinder is measurable after reading the path. No assertion
    about path measurability for the full uncountable product Borel field. -/
theorem Uses.measurable (p:Uses G s F) (e:Continuous F) (m:∀t,Measurable (Z t)) (x:X) :
    Measurable (fun ω=>F (bundle Z ω)) := by
  let read (ω:Ω) (u:↥G):=Z u ω
  let write (V:↥G→X):Records X:=fun t=>if h:t∈G then V ⟨t,h⟩ else x
  have c:Continuous write:=by
    apply continuous_pi
    intro u
    by_cases h:u∈G
    · simp only [write,dif_pos h]
      exact continuous_apply _
    simp only [write,dif_neg h]
    exact continuous_const
  have d:Measurable read:=measurable_pi_lambda _ (fun _=>m _)
  have y:(fun ω=>F (bundle Z ω))=(F ∘ write) ∘ read:=by
    funext ω
    apply p
    intro t b _ _
    simp only [coord,bundle,write,read,dif_pos b]
  rw [y]
  exact (e.comp c).measurable.comp d

theorem Uses.integrable (p:Uses G s F) (e:Continuous F) (m:∀t,Measurable (Z t)) (x:X) :
    Integrable (fun ω=>F (bundle Z ω)) π := by
  obtain ⟨C,d⟩:=isCompact_univ.exists_bound_of_continuousOn e.continuousOn
  exact (integrable_const (μ:=π) C).mono' (p.measurable e m x).aestronglyMeasurable
    (ae_of_all _ (fun _=>d _ (Set.mem_univ _)))

theorem Uses.integrableMul (p:Uses G s F) (e:Continuous F) (m:∀t,Measurable (Z t))
    (x:X) (c:Continuous f) (t:ℝ) : Integrable (fun ω=>F (bundle Z ω)*f (Z t ω)) π := by
  obtain ⟨C,d⟩:=isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact (((p.integrable (π:=π) e m x).norm).mul_const C).mono'
    (((p.measurable e m x).mul (c.measurable.comp (m t))).aestronglyMeasurable)
    (ae_of_all _ (fun _=>by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (d _ (Set.mem_univ _)) (norm_nonneg _)))

theorem Tested.marginal (j:Tested π Z Q) (p:Kernels Q K a)
    (h:∀ ω,Z 0 ω=x) (m:∀ t,Measurable (Z t)) (i:0≤t) : π.map (Z t)=K t x := by
  letI: IsMarkovKernel (K t):=(p.measures _ i).toIsMarkovKernel
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (m _).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    (p.measures _ i).integral _ _ f.continuous]
  have z:=j _ t (le_refl 0) i ∅ (fun _=>1) continuous_const (fun _ _ _=>rfl) f f.continuous
  simpa only [one_mul,h,sub_zero,integral_const,probReal_univ,one_smul] using z

#print axioms Uses.integrableMul
#print axioms Tested.marginal

end RealRestart.Transition

