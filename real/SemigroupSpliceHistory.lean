import SemigroupSplice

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

theorem ringMeasurable : Measurable ringTime :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const

theorem sliceMeasurable (l:Absorbed π Z τ K a x) (m:∀ t,Measurable (Y t)) (b t:ℝ) :
    Measurable (slice Z Y τ b t) := by
  change Measurable (fun w=>slice Z Y τ b t w)
  by_cases i:b≤t
  · simp only [slice,i,and_true]
    exact Measurable.ite (measurableSet_lt measurable_const (l.measurable.comp measurable_fst))
      ((m _).comp measurable_snd) ((l.coordinates _).comp measurable_fst)
  simp only [slice,i,and_false,if_false]
  exact (l.coordinates _).comp measurable_fst

theorem spliceMeasurable (l:Absorbed π Z τ K a x) (m:∀ t,Measurable (Y t))
    (y:∀ η,Cadlag (fun t=>Y t η)) (t:ℝ) : Measurable (splice Z Y τ t) := by
  let B (w:ℝ×Ω×Λ):=ringTime w.1
  let F (s:ℝ) (w:ℝ×Ω×Λ):=Y s w.2.2
  let u (w:ℝ×Ω×Λ):=max (t-B w) 0
  have c:Measurable B:=ringMeasurable.comp measurable_fst
  have d:MeasurableSet {w:ℝ×Ω×Λ|B w<τ w.2.1 ∧ B w≤t}:=
    (measurableSet_lt c (l.measurable.comp measurable_snd.fst)).inter
      (measurableSet_le c measurable_const)
  have e:Measurable (fun w=>F (min (max t 0) (u w)) w):=
    measurableEval (F:=F) (u:=u) ((measurable_const.sub c).max measurable_const)
      (fun _=>le_max_right _ _) (fun _ _ _=>(m _).comp measurable_snd.snd)
      (fun _=>y _) (le_max_right _ _)
  have h:splice Z Y τ t=(fun w=>if B w<τ w.2.1 ∧ B w≤t then F (min (max t 0) (u w)) w
      else Z t w.2.1):=by
    funext w
    change (if B w<τ w.2.1 ∧ B w≤t then Y (t-B w) w.2.2 else Z t w.2.1)=_
    split
    · rename_i i
      have b:0<B w:=ringPositive _
      unfold u
      rw [max_eq_left (sub_nonneg.mpr i.2),min_eq_right (by grind)]
    rfl
  rw [h]
  exact Measurable.ite d e ((l.coordinates _).comp measurable_snd.fst)

/-- Reinterpret a finite history under a fixed pre-clock path and clock. -/
def joined (Z:ℝ→Ω→X) (ω:Ω) (b:ℝ) (V:Records X) : Records X :=
  fun t=>if b≤t then coord (t-b) V else Z t ω

theorem joinedCont (Z:ℝ→Ω→X) (ω:Ω) (b:ℝ) : Continuous (joined Z ω b) := by
  apply continuous_pi
  intro t
  by_cases h:b≤t
  · simp only [joined,if_pos h]
    exact coordCont _
  simp only [joined,if_neg h]
  exact continuous_const

theorem Uses.joined (w:Uses G s F) (Z:ℝ→Ω→X) (ω:Ω) (b:ℝ) :
    Uses (G.image (·-b)) (s-b) (F ∘ Transition.joined Z ω b) := by
  intro U V h
  apply w
  intro t k _ i
  simp only [coord,Transition.joined]
  split
  · rename_i y
    exact h _ (Finset.mem_image.mpr ⟨t,k,rfl⟩) (sub_nonneg.mpr y) (sub_le_sub_right i _)
  rfl

theorem Uses.beforeRing (w:Uses G s F) (Z:ℝ→Ω→X) (Y:ℝ→Λ→X) (τ:Ω→ℝ)
    (k:s<b) (ω:Ω) (η:Λ) : F (bundle (slice Z Y τ b) (ω,η))=F (bundle Z ω) := by
  apply w
  intro t _ _ i
  simp only [coord,bundle,slice,not_le.mpr (i.trans_lt k),and_false,if_false]

#print axioms spliceMeasurable
#print axioms Uses.joined

end RealRestart.Transition

