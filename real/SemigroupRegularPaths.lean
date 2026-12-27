import SemigroupExcessive
import SemigroupSeparation
import SemigroupPaths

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

/-- Countably many oscillation and boundary-avoidance conditions. -/
def RegularRecord (Y:ℝ→Ω→X) (H:ι→X→ℝ) (U:X→ℝ) (ω:Ω) :=
  Limited H (rationalTrace Y ω) ∧
    ∀ q:QTime,0<U (Y (timeOf q) ω) → ∃ ε:ℝ,0<ε ∧
      ∀ t:QTime,t≤q → ε<U (Y (timeOf t) ω)

theorem regularAe [Countable ι] (j:Tested π Y Q) (p:Kernels Q K a)
    (m:∀ t,Measurable (Y t)) (v:Criterion Q a H U) :
    ∀ᵐ ω ∂π,RegularRecord Y H U ω := by
  exact (j.limited p m v).and (j.decreasing p m v.lifetime).separated

theorem measurableCore {P:Ω→Prop} (h:∀ᵐ ω ∂π,P ω) :
    ∃ B:Set Ω,MeasurableSet B ∧ (∀ᵐ ω ∂π,ω∈B) ∧ ∀ ω∈B,P ω := by
  obtain ⟨D,k,d,z⟩:=exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Dᶜ,d.compl,?_,fun ω w=>not_not.mp (fun v=>w (k v))⟩
  rw [ae_iff]
  simpa only [Set.mem_compl_iff,not_not,Set.setOf_mem_eq] using z

theorem RegularRecord.hit {ω:Ω} (w:RegularRecord Y H U ω)
    (v:Criterion Q a H U) (l:Absorbed π Y τ K a x) (i:0≤t) :
    extendRight (rationalTrace Y ω) t=a ↔ τ ω≤t := by
  have r:=w.1.extendsAt v.separates i
  letI:=afterNonempty i
  constructor
  · intro e
    by_contra! h
    obtain ⟨q,j,k⟩:=betweenTime i h
    have g:0<U (Y (timeOf q) ω):=lt_of_le_of_ne (v.lifetime.nonnegative _)
      (fun p=>not_le_of_gt k ((l.atTime (timeNonneg _) ω).mpr ((v.vanishes _).mp p.symm)))
    obtain ⟨ε,b,d⟩:=w.2 q g
    have z:ε≤U (extendRight (rationalTrace Y ω) t):=by
      apply ge_of_tendsto ((v.lifetime.continuous.tendsto _).comp r)
      exact afterEventually.mpr ⟨_,j,fun u _ p=>(d u (leTime.mp p.le)).le⟩
    rw [e,(v.vanishes a).mpr rfl] at z
    exact (not_le_of_gt b) z
  intro h
  apply tendsto_nhds_unique r
  apply tendsto_const_nhds.congr'
  exact afterEventually.mpr ⟨t+1,by grind,fun q g _=>
    ((l.atTime (timeNonneg q) ω).mp (h.trans g.le)).symm⟩

/-- A deterministic stopped path used only on a single exceptional set. -/
def fallback (a x:X) (τ:Ω→ℝ) (t:ℝ) (ω:Ω) := if τ ω≤t then a else x

theorem fallbackCadlag (a x:X) (τ:Ω→ℝ) (ω:Ω) :
    Cadlag (fun t=>fallback a x τ t ω) := by
  constructor
  · intro s _
    apply tendsto_const_nhds.congr'
    by_cases i:τ ω≤s
    · filter_upwards [self_mem_nhdsWithin] with t k
      simp only [fallback,if_pos i,if_pos (i.trans (le_of_lt k))]
    filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge i)] with t k
    simp only [fallback,if_neg i,if_neg (not_le_of_gt k.2)]
  intro s _
  by_cases i:τ ω<s
  · refine ⟨a,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT i] with t k
    exact (if_pos k.1.le).symm
  refine ⟨x,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t k
  exact (if_neg (not_le_of_gt (lt_of_lt_of_le k (le_of_not_gt i)))).symm

#print axioms RegularRecord.hit

end RealRestart.Transition

