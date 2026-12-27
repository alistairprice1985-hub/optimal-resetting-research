import SemigroupEvents
import SemigroupCadlag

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

theorem pastMonotone (Y:ℝ→Ω→X) : Monotone (past Y) := by
  intro s t i
  unfold past
  refine iSup_le ?_
  intro q
  exact le_iSup (fun u:↥(Set.Icc (0:ℝ) t)=>MeasurableSpace.comap (Y u) inferInstance)
    ⟨q.val,q.property.1,q.property.2.trans i⟩

theorem present (Y:ℝ→Ω→X) (i:0≤t) : Measurable[past Y t] (Y t) := by
  apply Measurable.of_comap_le
  unfold past
  exact le_iSup (fun u:↥(Set.Icc (0:ℝ) t)=>MeasurableSpace.comap (Y u) inferInstance)
    ⟨t,i,le_rfl⟩

/-- Nonnegative continuous functions which decrease under the semigroup. -/
structure Excessive (Q:ℝ→(X→ℝ)→X→ℝ) (f:X→ℝ) : Prop where
  continuous : Continuous f
  nonnegative : ∀ x,0≤f x
  decreases : ∀ t:ℝ,0≤t → ∀ x,Q t f x≤f x

structure Criterion (Q:ℝ→(X→ℝ)→X→ℝ) (a:X) (H:ι→X→ℝ) (U:X→ℝ) : Prop where
  separates : Separators H
  decreases : ∀ i,Excessive Q (H i)
  lifetime : Excessive Q U
  vanishes : ∀ x,U x=0 ↔ x=a
  initial : ∀ f:X→ℝ,Continuous f → ∀ x:X,Tendsto (fun t=>Q t f x) (𝓝[>] 0) (𝓝 (f x))

def rationalTrace (Y:ℝ→Ω→X) (ω:Ω) (q:QTime) := Y (timeOf q) ω

theorem Tested.decreasing (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (v:Excessive Q f) :
    Decreasing π (fun q=>past Y (timeOf q)) (fun q ω=>f (Y (timeOf q) ω)) := by
  refine ⟨fun _ _ k=>pastMonotone _ (leTime.mpr k),
    fun q=>(pastLe m _).trans (cylinderLe _ _),
    fun q=>v.continuous.measurable.comp (present Y (timeNonneg q)),
    fun q=>composed (m _) v.continuous,fun q ω=>v.nonnegative _,?_⟩
  intro s t k A h
  have l:=leTime.mpr k
  have i:=sub_nonneg.mpr l
  rw [j.history p m (timeNonneg s) l h v.continuous]
  exact setIntegral_mono_ae (composed (π:=π) (m _) ((p.op _ i).continuous _ v.continuous)).integrableOn
    (composed (π:=π) (m _) v.continuous).integrableOn (ae_of_all _ (fun _=>v.decreases _ i _))

theorem Tested.limited [Countable ι] (j:Tested π Y Q) (p:Kernels Q K a)
    (m:∀ t,Measurable (Y t)) (v:Criterion Q a H U) :
    ∀ᵐ ω ∂π, Limited H (rationalTrace Y ω) := by
  unfold Limited
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro a₀
  rw [ae_all_iff]
  intro b
  rw [ae_all_iff]
  intro h
  rw [ae_all_iff]
  exact (j.decreasing p m (v.decreases i)).bounded h

#print axioms Tested.limited

end RealRestart.Transition

