import SemigroupGrid

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}
open ProbabilityTheory
variable {Q:ℝ→(X→ℝ)→X→ℝ} {K:ℝ→Kernel X X} {a x:X} {s t u h v:ℝ}
variable {μ ν:ProbabilityMeasure (Records X)} {G D:Finset ℝ} {F:Records X→ℝ}

/-- A continuous moment identity prevents any positive future reward
    when its continuous conditional mean at time s vanishes. -/
theorem detects {H R:Records X→ℝ} (h:Continuous H) (r:Continuous R) (p:0≤R)
    (d:∀ F:ℝ→ℝ,Continuous F →
      (∫ ω,F (H ω)*R ω ∂(μ:Measure (Records X)))=
        ∫ ω,F (H ω)*H ω ∂(μ:Measure (Records X))) :
    ∀ᵐ ω ∂(μ:Measure (Records X)), H ω=0 → R ω=0 := by
  let D:=H ⁻¹' {0}
  let π:Measure (Records X):=μ
  have hd:MeasurableSet D:=h.measurable (measurableSet_singleton _)
  have g:Integrable (D.indicator R) π:=
    (r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hd
  have n:0≤D.indicator R:=Set.indicator_nonneg (fun ω _=>p ω)
  have z:(∫ ω,D.indicator R ω ∂π)=0:=by
    apply le_antisymm _ (integral_nonneg n)
    by_contra! i
    let ε:ℝ:=(∫ ω,D.indicator R ω ∂π)/2
    have l:0<ε:=half_pos i
    let F:ℝ→ℝ:=fun y=>max (ε-y) 0
    have a:Continuous F:=(continuous_const.sub continuous_id).max continuous_const
    have g₀:Integrable (fun ω=>F (H ω)*R ω) π:=
      ((a.comp h).mul r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have g₁:Integrable (fun ω=>F (H ω)*H ω) π:=
      ((a.comp h).mul h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have b:(fun ω=>ε*D.indicator R ω)≤fun ω=>F (H ω)*R ω:=by
      intro ω
      change ε*D.indicator R ω≤F (H ω)*R ω
      by_cases u:ω∈D
      · have w:H ω=0:=u
        rw [Set.indicator_of_mem u,w]
        show ε*R ω≤max (ε-0) 0*R ω
        rw [sub_zero,max_eq_left l.le]
      rw [Set.indicator_of_notMem u,mul_zero]
      exact mul_nonneg (le_max_right _ _) (p ω)
    have c:(fun ω=>F (H ω)*H ω)≤fun _=>ε*ε:=by
      intro ω
      change max (ε-H ω) 0 * H ω ≤ ε * ε
      by_cases u:H ω≤0
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) u) (mul_self_nonneg ε)
      by_cases v:H ω≤ε
      · exact mul_le_mul (max_le (sub_le_self _ (le_of_not_ge u)) l.le) v (le_of_not_ge u) l.le
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge v)),zero_mul]
      exact mul_self_nonneg ε
    have w:=integral_mono (g.const_mul ε) g₀ b
    change (∫ ω,ε*D.indicator R ω ∂π) ≤ ∫ ω,F (H ω)*R ω ∂(μ:Measure _) at w
    rw [integral_const_mul,d _ a] at w
    have y:=(w.trans (integral_mono g₁ (integrable_const _) c))
    rw [integral_const,probReal_univ,one_smul] at y
    exact (lt_of_le_of_lt (le_of_mul_le_mul_left y l) (half_lt_self i)).false
  filter_upwards [(integral_eq_zero_iff_of_nonneg n g).mp z] with ω w v
  have k:ω∈D:=v
  exact (Set.indicator_of_mem k R).symm.trans w

structure WeakLaw (Q:ℝ→(X→ℝ)→X→ℝ) (K:ℝ→Kernel X X) (a x:X)
    (μ:ProbabilityMeasure (Records X)) : Prop where
  kernels : Kernels Q K a
  moments : ∀ G,Good Q x G μ

namespace WeakLaw
variable (j:WeakLaw Q K a x μ)
include j

theorem marginal (i:0≤t) : (μ:Measure (Records X)).map (coord t)=K t x := by
  letI: IsMarkovKernel (K t):=(j.kernels.measures _ i).toIsMarkovKernel
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (coordCont _).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    (j.kernels.measures _ i).integral _ _ f.continuous]
  have z:=j.moments {0,t}
  have d:=z.2 0 t (by simp) (by simp) le_rfl i (fun _=>1) continuous_const
    (fun _ _ _=>rfl) _ f.continuous
  simp only [one_mul,sub_zero] at d
  exact d.trans (z.1 _ ((j.kernels.op _ i).continuous _ f.continuous))

theorem absorbing (l:0≤s) (i:s≤t) :
    ∀ᵐ ω ∂(μ:Measure (Records X)),coord s ω=a → coord t ω=a := by
  let g:X→ℝ:=fun y=>dist y a
  have e:Continuous g:=continuous_id.dist continuous_const
  let H:=Q (t-s) g
  have b:=sub_nonneg.mpr i
  have d:Continuous H:=(j.kernels.op _ b).continuous _ e
  have y:H a=0:=(j.kernels.fixed _ b _ e).trans (dist_self _)
  have z:∀ F:ℝ→ℝ,Continuous F →
      (∫ ω,F (H (coord s ω))*g (coord t ω) ∂(μ:Measure (Records X)))=
        ∫ ω,F (H (coord s ω))*H (coord s ω) ∂(μ:Measure (Records X)):=by
    intro F h
    exact (j.moments {s,t}).2 s t (by simp) (by simp) l i (fun ω=>F (H (coord s ω)))
      (h.comp (d.comp (coordCont s))) (fun ω η u=>congrArg (fun z=>F (H z))
      (u s (by simp) l le_rfl)) _ e
  filter_upwards [detects (d.comp (coordCont s)) (e.comp (coordCont t)) (fun _=>dist_nonneg) z]
    with ω k p
  exact dist_eq_zero.mp (k ((congrArg H p).trans y))

end WeakLaw

#print axioms WeakLaw.marginal
#print axioms WeakLaw.absorbing

end RealRestart.Transition

