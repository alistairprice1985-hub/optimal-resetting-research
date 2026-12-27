import SemigroupRegularPaths
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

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

/-- Use right limits on a measurable full-probability set. -/
def version (Y:ℝ→Ω→X) (τ:Ω→ℝ) (a x:X) (B:Set Ω) (t:ℝ) (ω:Ω) :=
  if ω∈B then extendRight (rationalTrace Y ω) (max t 0) else fallback a x τ t ω

theorem versionAt {ω:Ω} (w:ω∈B) (i:0≤t) :
    version Y τ a x B t ω=extendRight (rationalTrace Y ω) t := by
  rw [version,if_pos w,max_eq_left i]

theorem versionMeasurable (v:Criterion Q a H U) (l:Absorbed π Y τ K a x)
    (d:MeasurableSet B) (h:∀ ω∈B,RegularRecord Y H U ω) (t:ℝ) :
    Measurable (version Y τ a x B t) := by
  let α:=max t 0
  letI: (afterQ α).NeBot:=afterNonempty (le_max_right _ _)
  letI: IsCountablyGenerated (afterQ α):=by unfold afterQ;infer_instance
  let f (q:QTime) (ω:Ω):=if ω∈B then Y (timeOf q) ω else fallback a x τ t ω
  have f₀:Measurable (fallback a x τ t):=Measurable.ite
    (measurableSet_le l.measurable measurable_const) measurable_const measurable_const
  apply measurable_of_tendsto_metrizable' (f:=f) (afterQ α) (fun q=>
    Measurable.ite d (l.coordinates _) f₀)
  rw [tendsto_pi_nhds]
  intro ω
  by_cases w:ω∈B
  · simp only [f,version,if_pos w]
    exact (h _ w).1.extendsAt v.separates (le_max_right _ _)
  simp only [f,version,if_neg w]
  exact tendsto_const_nhds

theorem versionCadlag (v:Criterion Q a H U) (h:∀ ω∈B,RegularRecord Y H U ω) (ω:Ω) :
    Cadlag (fun t=>version Y τ a x B t ω) := by
  by_cases w:ω∈B
  · have z:=(h _ w).1.cadlag v.separates
    constructor
    · intro s i
      rw [versionAt w i]
      apply (z.right _ i).congr'
      filter_upwards [self_mem_nhdsWithin] with t k
      exact (versionAt w (i.trans (le_of_lt k))).symm
    intro s i
    obtain ⟨y,u⟩:=z.left _ i
    refine ⟨y,u.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT i] with t k
    exact (versionAt w k.1.le).symm
  simp only [version,if_neg w]
  exact fallbackCadlag _ _ _ _

theorem versionVisits (v:Criterion Q a H U) (l:Absorbed π Y τ K a x)
    (l₀:∀ ω,Y 0 ω=x) (h:∀ ω∈B,RegularRecord Y H U ω) (ω:Ω) :
    {t:ℝ|0≤t ∧ version Y τ a x B t ω=a}=Set.Ici (τ ω) := by
  have g (t:ℝ) (i:0≤t):version Y τ a x B t ω=a ↔ τ ω≤t:=by
    by_cases w:ω∈B
    · rw [versionAt w i]
      exact (h _ w).hit v l i
    have f:x=a → τ ω≤t:=fun q=>((l.atTime le_rfl ω).mpr ((l₀ ω).trans q)).trans i
    rw [version,if_neg w,fallback]
    grind
  ext t
  constructor
  · exact fun r=>(g t r.1).mp r.2
  intro r
  have i:=(l.nonneg ω).trans r
  exact ⟨i,(g t i).mpr r⟩

#print axioms versionMeasurable
#print axioms versionVisits

end RealRestart.Transition

