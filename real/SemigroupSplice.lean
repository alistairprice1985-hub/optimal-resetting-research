import SemigroupHistoryPayoff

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

/-- Follow Z until its death or a clock b, whichever comes first. Switch to Y
    only on a strict win of the clock. Ties go to the absorbing state. -/
def slice (Z:ℝ→Ω→X) (Y:ℝ→Λ→X) (τ:Ω→ℝ) (b t:ℝ) (w:Ω×Λ) :=
  if b<τ w.1 ∧ b≤t then Y (t-b) w.2 else Z t w.1

/-- Null rings at nonpositive times are mapped to a harmless positive time. -/
def ringTime (b:ℝ):=if 0<b then b else 1

def splice (Z:ℝ→Ω→X) (Y:ℝ→Λ→X) (τ:Ω→ℝ) (t:ℝ) (w:ℝ×Ω×Λ) :=
  slice Z Y τ (ringTime w.1) t w.2

def spliceTime (τ:Ω→ℝ) (σ:Λ→ℝ) (w:ℝ×Ω×Λ) :=
  if ringTime w.1<τ w.2.1 then ringTime w.1+σ w.2.2 else τ w.2.1

theorem ringPositive (b:ℝ) : 0<ringTime b := by
  unfold ringTime
  split <;> grind

theorem spliceInitial (l:∀ ω,Z 0 ω=x) (w:ℝ×Ω×Λ) : splice Z Y τ 0 w=x := by
  simp [splice,slice,not_le_of_gt (ringPositive w.1),l]

theorem spliceVisits (l:Absorbed π Z τ K a x) (y:Absorbed ν Y σ H a o) (w:ℝ×Ω×Λ) :
    {t:ℝ|0≤t ∧ splice Z Y τ t w=a}=Ici (spliceTime τ σ w) := by
  have h:=ringPositive w.1
  have d:=l.nonneg w.2.1
  have u:=y.nonneg w.2.2
  ext t
  simp only [mem_setOf_eq,mem_Ici,spliceTime,splice,slice]
  by_cases i:0≤t
  · rw [and_iff_right i]
    by_cases k:ringTime w.1≤t
    · split
      · rw [←y.atTime (sub_nonneg.mpr k)]
        grind
      rw [←l.atTime i]
      grind
    rw [if_neg (fun g=>k g.2),←l.atTime i]
    split <;> grind
  split_ifs <;> grind

theorem spliceCadlag (l:∀ ω,Cadlag (fun t=>Z t ω)) (y:∀ η,Cadlag (fun t=>Y t η))
    (w:ℝ×Ω×Λ) : Cadlag (fun t=>splice Z Y τ t w) := by
  let b:=ringTime w.1
  by_cases g:b<τ w.2.1
  · have d:(fun t=>splice Z Y τ t w)=(fun t=>if b≤t then Y (t-b) w.2.2 else Z t w.2.1):=by
      funext t
      simp only [splice,slice,show ringTime w.1=b from rfl,g,true_and]
    rw [d]
    constructor
    · intro t i
      by_cases k:b≤t
      · rw [if_pos k]
        have h:Tendsto (fun u:ℝ=>u-b) (𝓝[>] t) (𝓝[>] (t-b)):=by
          apply tendsto_nhdsWithin_iff.mpr
          exact ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _,
            (eventually_mem_nhdsWithin).mono (fun _ j=>sub_lt_sub_right (mem_Ioi.mp j) _)⟩
        apply (((y _).right _ (sub_nonneg.mpr k)).comp h).congr'
        filter_upwards [self_mem_nhdsWithin] with u j
        exact (if_pos (k.trans (mem_Ioi.mp j).le)).symm
      rw [if_neg k]
      apply ((l _).right t i).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (not_le.mp k))] with u j
      exact (if_neg (not_le.mpr (mem_Iio.mp j))).symm
    intro t i
    by_cases k:b<t
    · obtain ⟨x,v⟩:=(y w.2.2).left _ (sub_pos.mpr k)
      have h:Tendsto (fun u:ℝ=>u-b) (𝓝[<] t) (𝓝[<] (t-b)):=by
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _,
          (eventually_mem_nhdsWithin).mono (fun _ j=>sub_lt_sub_right (mem_Iio.mp j) _)⟩
      refine ⟨x,(v.comp h).congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds k)] with u j
      exact (if_pos (mem_Ioi.mp j).le).symm
    obtain ⟨x,v⟩:=(l w.2.1).left t i
    refine ⟨x,v.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u j
    exact (if_neg (not_le.mpr ((mem_Iio.mp j).trans_le (not_lt.mp k)))).symm
  have h:¬ringTime w.1<τ w.2.1:=g
  simpa only [splice,slice,h,false_and,if_false] using l w.2.1

#print axioms spliceVisits
#print axioms spliceCadlag

end RealRestart.Transition

