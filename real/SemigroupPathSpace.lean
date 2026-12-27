import SemigroupGrid
import Mathlib.MeasureTheory.Measure.Prokhorov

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

theorem finiteGrid (j:Kernels Q K a) (x:X) (G:Finset ℝ) :
    ∃ μ,Good Q x (insert (0:ℝ) G) μ := by
  induction G using Finset.induction_on_max with
  | h0 => exact firstGrid j x
  | step t D z ih =>
    obtain ⟨μ,g⟩:=ih
    rw [Finset.insert_comm]
    by_cases i:0<t
    · let D₀:=insert (0:ℝ) D
      have p:0∈D₀:=Finset.mem_insert_self _ _
      have h:D₀.Nonempty:=⟨_,p⟩
      have b:=Finset.max'_mem D₀ h
      apply g.extend j b (Finset.le_max' _ _ p) (fun y u=>Finset.le_max' _ _ u)
      rcases Finset.mem_insert.mp b with w|w
      · exact w.trans_lt i
      exact z _ w
    refine ⟨μ,g.shrink ?_⟩
    intro y p q
    rcases Finset.mem_insert.mp p with rfl|v
    · rw [le_antisymm (le_of_not_gt i) q]
      exact Finset.mem_insert_self _ _
    exact v

theorem closedAll {ι:Sort*} {p:ι→ProbabilityMeasure (Records X)→Prop}
    (h:∀ i,IsClosed {μ|p i μ}) : IsClosed {μ|∀ i,p i μ} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem integralCont (h:Continuous F) :
    Continuous (fun μ:ProbabilityMeasure (Records X)=>∫ ω,F ω ∂(μ:Measure (Records X))) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨F,h⟩: ContinuousMap (Records X) ℝ)

theorem goodClosed (j:Kernels Q K a) (x:X) (G:Finset ℝ) : IsClosed {μ|Good Q x G μ} := by
  unfold Good
  rw [Set.setOf_and]
  apply IsClosed.inter
  · apply closedAll
    intro f
    apply closedAll
    intro h
    exact isClosed_eq (integralCont (h.comp (coordCont 0))) continuous_const
  apply closedAll
  intro s
  apply closedAll
  intro t
  apply closedAll
  intro _
  apply closedAll
  intro _
  apply closedAll
  intro _
  apply closedAll
  intro k
  apply closedAll
  intro F
  apply closedAll
  intro e
  apply closedAll
  intro _
  apply closedAll
  intro f
  apply closedAll
  intro h
  have d:=(j.op _ (sub_nonneg.mpr k)).continuous _ h
  exact isClosed_eq (integralCont (e.mul (h.comp (coordCont t))))
    (integralCont (e.mul (d.comp (coordCont s))))

/-- Existence of one common probability space with all the finite-dimensional
    Markov identities simultaneously, including the time-zero condition. -/
theorem pathMeasure (j:Kernels Q K a) (x:X) : ∃ μ,∀ G,Good Q x G μ := by
  obtain ⟨μ,d⟩:=CompactSpace.iInter_nonempty (goodClosed j x) (by
    intro D
    obtain ⟨μ,v⟩:=finiteGrid j x (D.biUnion id)
    refine ⟨μ,Set.mem_iInter.mpr ?_⟩
    intro G
    apply Set.mem_iInter.mpr
    intro p
    exact v.shrink (fun t q _=>Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨G,p,q⟩)))
  exact ⟨μ,Set.mem_iInter.mp d⟩

#print axioms pathMeasure

end RealRestart.Transition

