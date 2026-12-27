import SemigroupRegularize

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

variable {A D:Set X} {h ε L:ℝ} {n k:ℕ}

/-- A continuous majorant for landing in D whose expected value is uniformly
    o(h) for a start in A. -/
def Rare (Q:ℝ→(X→ℝ)→X→ℝ) (A D:Set X) :=
  ∃f:X→ℝ,Continuous f ∧ (∀x,0≤f x) ∧ (∀x∈D,1≤f x) ∧
    ∀ ε:ℝ,0<ε → ∃δ:ℝ,0<δ ∧ ∀h:ℝ,0<h → h≤δ → ∀x∈A,Q h f x≤h*ε

theorem rareStep (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (u:IsOpen A) (v:IsOpen D) (w:Rare Q A D) (b:0<ε) :
    ∃δ:ℝ,0<δ ∧ ∀h:ℝ,0<h → h≤δ → ∀s:ℝ,0≤s →
      π.real (Y s ⁻¹' A ∩ Y (s+h) ⁻¹' D)≤h*ε := by
  obtain ⟨f,q,g,y,z⟩:=w
  obtain ⟨δ,l,k⟩:=z _ b
  refine ⟨δ,l,?_⟩
  intro h i r s e
  let E:=Y s ⁻¹' A
  let F:=Y (s+h) ⁻¹' D
  have d:MeasurableSet E:=m _ u.measurableSet
  have a₀:MeasurableSet F:=m _ v.measurableSet
  have r₀:=composed (π:=π) (m (s+h)) q
  have t:π.real (E ∩ F)≤∫ ω in E,f (Y (s+h) ω) ∂π:=by
    have y₀:F.indicator (fun _=>1:Ω→ℝ)≤(fun ω=>f (Y (s+h) ω)):=by
      intro ω
      by_cases w:ω∈F
      · rw [Set.indicator_of_mem w]
        exact y _ w
      rw [Set.indicator_of_notMem w]
      exact g _
    have l:=integral_mono (μ:=π.restrict E) ((integrable_const _).indicator a₀)
      r₀.integrableOn y₀
    rw [integral_indicator_const _ a₀,smul_eq_mul,mul_one,measureReal_restrict_apply a₀,
      Set.inter_comm] at l
    exact l
  apply t.trans
  rw [j.history p m e (le_add_of_nonneg_right i.le) (present Y e u.measurableSet) q,add_sub_cancel_left]
  have c:=(p.op _ i.le).continuous _ q
  have d₀:=setIntegral_mono_on (μ:=π) (composed (π:=π) (m s) c).integrableOn
    (integrable_const (h*ε)).integrableOn d (fun ω e=>k h i r (Y s ω) e)
  rw [setIntegral_const,smul_eq_mul] at d₀
  have e₀:π.real E≤1:=by simpa using (measureReal_mono (Set.subset_univ E) (μ:=π))
  exact d₀.trans (mul_le_of_le_one_left (mul_nonneg i.le b.le) e₀)

#print axioms rareStep

end RealRestart.Transition

