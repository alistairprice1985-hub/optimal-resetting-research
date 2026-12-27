import SemigroupExcessive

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
variable {Ω ι:Type} [MeasurableSpace Ω] {π:Measure Ω} [IsProbabilityMeasure π]
variable {Y Z:ℝ→Ω→X} {τ:Ω→ℝ} {K:ℝ→Kernel X X} {Q:ℝ→(X→ℝ)→X→ℝ} {a x:X}
variable {s t u z:ℝ} {S:ℝ→ℝ} {B:Set Ω} {H:ι→X→ℝ} {U:X→ℝ}

theorem afterPositive (t:ℝ) : ∀ᶠ q in afterQ t,t<timeOf q :=
  afterEventually.mpr ⟨t+1,by grind,fun _ i _=>i⟩

theorem lagTends (t:ℝ) : Tendsto (fun q=>timeOf q-t) (afterQ t) (𝓝[>] 0) := by
  have h:Tendsto timeOf (afterQ t) (𝓝[>] t):=tendsto_comap
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa only [sub_self] using ((tendsto_nhdsWithin_iff.mp h).1.sub_const t),
    (afterPositive t).mono (fun _ i=>sub_pos.mpr i)⟩

theorem Tested.pair (j:Tested π Y Q) (i:0≤s) (k:s≤t) (h:Continuous f) (l:Continuous g) :
    (∫ ω,f (Y s ω)*g (Y t ω) ∂π)=∫ ω,f (Y s ω)*Q (t-s) g (Y s ω) ∂π :=
  j s t i k {s} (fun ω=>f (coord s ω)) (h.comp (coordCont s))
    (fun _ _ b=>congrArg f (b s (Finset.mem_singleton_self _) i le_rfl)) _ l

theorem Kernels.bound (p:Kernels Q K a) (h:Continuous g) (l:∀ x,‖g x‖≤z)
    (i:0≤t) (x:X) : ‖Q t g x‖≤z := by
  letI: IsMarkovKernel (K t):=(p.measures _ i).toIsMarkovKernel
  rw [←(p.measures _ i).integral _ _ h]
  have d:=norm_integral_le_of_norm_le_const (μ:=K t x) (f:=g) (ae_of_all _ l)
  rw [probReal_univ,mul_one] at d
  exact d

theorem Tested.closeLimit (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (v:Criterion Q a H U) (i:0≤t) (h:Continuous f) (l:Continuous g) :
    Tendsto (fun q:QTime=>∫ ω,f (Y t ω)*g (Y (timeOf q) ω) ∂π)
      (afterQ t) (𝓝 (∫ ω,f (Y t ω)*g (Y t ω) ∂π)) := by
  letI : IsCountablyGenerated (afterQ t):=by unfold afterQ;infer_instance
  obtain ⟨C,hC⟩:=isCompact_univ.exists_bound_of_continuousOn l.continuousOn
  let Z (q:QTime) (ω:Ω):=f (Y t ω)*Q (timeOf q-t) g (Y t ω)
  have y: Tendsto (fun q=>∫ ω,Z q ω ∂π) (afterQ t) (𝓝 (∫ ω,f (Y t ω)*g (Y t ω) ∂π)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω=>‖f (Y t ω)‖*C) _ _
      ((composed (π:=π) (m t) h).norm.mul_const _)
    · filter_upwards with ω
      exact tendsto_const_nhds.mul ((v.initial _ l _).comp (lagTends t))
    · filter_upwards [afterPositive t] with q k
      exact ((h.measurable.comp (m t)).mul
        (((p.op _ (sub_nonneg.mpr k.le)).continuous _ l).measurable.comp (m t))).aestronglyMeasurable
    filter_upwards [afterPositive t] with q k
    filter_upwards with ω
    unfold Z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (p.bound l (fun x=>hC _ (Set.mem_univ x)) (sub_nonneg.mpr k.le) _) (norm_nonneg _)
  exact y.congr' ((afterPositive t).mono (fun q k=>(j.pair i k.le h l).symm))

/-- Identify the continuous two-time moments of any right-limit candidate. -/
theorem Tested.rightMoment (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (v:Criterion Q a H U) (i:0≤t) (h:Continuous f) (l:Continuous g) (W:Ω→X)
    (d:∀ᵐ ω ∂π,Tendsto (rationalTrace Y ω) (afterQ t) (𝓝 (W ω))) :
    (∫ ω,f (Y t ω)*g (W ω) ∂π)=∫ ω,f (Y t ω)*g (Y t ω) ∂π := by
  letI:=afterNonempty i
  letI : IsCountablyGenerated (afterQ t):=by unfold afterQ;infer_instance
  obtain ⟨C,hC⟩:=isCompact_univ.exists_bound_of_continuousOn l.continuousOn
  refine tendsto_nhds_unique ?_ (j.closeLimit p m v i h l)
  apply tendsto_integral_filter_of_dominated_convergence (fun ω=>‖f (Y t ω)‖*C) _ _
    ((composed (π:=π) (m t) h).norm.mul_const _)
  · filter_upwards [d] with ω k
    exact tendsto_const_nhds.mul ((l.tendsto _).comp k)
  · filter_upwards with q
    exact ((h.measurable.comp (m t)).mul (l.measurable.comp (m _))).aestronglyMeasurable
  filter_upwards with q
  filter_upwards with ω
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _ (Set.mem_univ _)) (norm_nonneg _)

#print axioms Tested.rightMoment

end RealRestart.Transition

