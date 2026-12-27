import SemigroupMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open ProbabilityTheory
variable {Q:ℝ→(X→ℝ)→X→ℝ} {K:ℝ→Kernel X X} {a:X}

structure Family (Q:ℝ→(X→ℝ)→X→ℝ) (a:X) : Prop where
  op : ∀ t:ℝ,0≤t → Operator (Q t)
  initial : ∀ f,Continuous f → Q 0 f=f
  fixed : ∀ t:ℝ,0≤t → ∀ f,Continuous f → Q t f a=f a
  compose : ∀ s t:ℝ,0≤s → 0≤t → ∀ f,Continuous f → Q (s+t) f=Q t (Q s f)

/-- Transition probabilities at every nonnegative time, with an absorbing point. -/
structure Kernels (Q:ℝ→(X→ℝ)→X→ℝ) (K:ℝ→Kernel X X) (a:X) : Prop extends Family Q a where
  measures : ∀ t:ℝ,0≤t → Represents (Q t) (K t)
  dirac : ∀ x,K 0 x=Measure.dirac x
  stop : ∀ t:ℝ,0≤t → K t a=Measure.dirac a
  chapman : ∀ s t:ℝ,0≤s → 0≤t → K (s+t)=K s ∘ₖ K t

theorem Represents.diracAt {κ:Kernel X X} (h:Represents P κ) (x:X)
    (p:∀ f,Continuous f → P f x=f x) : κ x=Measure.dirac x := by
  letI:=h.toIsMarkovKernel
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [h.integral _ _ f.continuous,integral_dirac,p _ f.continuous]

theorem Family.construct (p:Family Q a) : ∃ K,Kernels Q K a := by
  have h (t:ℝ): ∃ κ,Represents (Q (max t 0)) κ :=
    (p.op _ (le_max_right _ _)).kernel
  let K:ℝ→Kernel X X:=fun t=>Classical.choose (h t)
  have w (t:ℝ) (i:0≤t) : Represents (Q t) (K t) := by
    have v : Represents (Q (max t 0)) (K t):=Classical.choose_spec (h t)
    rw [max_eq_left i] at v
    exact v
  refine ⟨K,p,w,fun x=>(w 0 le_rfl).diracAt x (fun f hf=>congrFun (p.initial _ hf) x),
    fun t i=>(w t i).diracAt a (p.fixed t i),?_⟩
  intro s t j i
  have u:=w s j
  have v:=w t i
  letI:=u.toIsMarkovKernel
  letI:=v.toIsMarkovKernel
  apply (w (s+t) (add_nonneg j i)).unique
  refine ⟨inferInstance,?_⟩
  intro x f hf
  have h₀: Integrable f ((K s ∘ₖ K t) x) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Kernel.integral_comp h₀,p.compose _ _ j i _ hf]
  simp_rw [u.integral _ _ hf]
  exact v.integral _ _ ((p.op s j).continuous _ hf)
#print axioms Family.construct

end RealRestart.Transition

