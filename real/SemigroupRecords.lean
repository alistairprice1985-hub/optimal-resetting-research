import SemigroupKernels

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

/-- Coordinate records use the full Borel sigma algebra of the compact product. -/
def Records (X:Type) := ℝ→X

namespace Records
instance topology : TopologicalSpace (Records X) := inferInstanceAs (TopologicalSpace (ℝ→X))
instance compact : CompactSpace (Records X) := inferInstanceAs (CompactSpace (ℝ→X))
instance separation : T2Space (Records X) := inferInstanceAs (T2Space (ℝ→X))
instance measurable : MeasurableSpace (Records X) := borel _
instance borelSpace : BorelSpace (Records X) := ⟨rfl⟩
end Records

def coord (t:ℝ) (ω:Records X) := (show ℝ→X from ω) t
def write (t:ℝ) (p:Records X × X) : Records X :=
  Function.update (show ℝ→X from p.1) t p.2

theorem coordCont (t:ℝ) : Continuous (coord (X:=X) t) :=
  continuous_apply (A:=fun _ : ℝ=>X) t

theorem writeCont (t:ℝ) : Continuous (write (X:=X) t) :=
  continuous_update (A:=fun _ : ℝ=>X) t

theorem written (ω:Records X) (y:X) (t:ℝ) : coord t (write t (ω,y))=y := by
  unfold coord write
  exact Function.update_self _ _ _

theorem unchanged (ω:Records X) (y:X) (p:s≠t) : coord s (write t (ω,y))=coord s ω := by
  unfold coord write
  exact Function.update_of_ne p _ _

variable {μ ν:ProbabilityMeasure (Records X)} {κ:Kernel X X} {F:Records X→ℝ}

def Advance (μ ν:ProbabilityMeasure (Records X)) (u t:ℝ) (κ:Kernel X X) :=
  ∀ F:Records X→ℝ,Continuous F →
    (∫ ω,F ω ∂(ν:Measure (Records X)))=
      ∫ ω, ∫ y,F (write t (ω,y)) ∂κ (coord u ω) ∂(μ:Measure (Records X))

theorem nextRecord (μ:ProbabilityMeasure (Records X)) (u t:ℝ)
    (κ:Kernel X X) [IsMarkovKernel κ] : ∃ ν,Advance μ ν u t κ := by
  let η:=κ.comap (coord u) (coordCont _).measurable
  let π:Measure (Records X × X):=(μ:Measure _) ⊗ₘ η
  haveI y:IsProbabilityMeasure π:=by unfold π η;infer_instance
  have w:Continuous (write (X:=X) t):=writeCont t
  have g:IsProbabilityMeasure (π.map (write t)):=Measure.isProbabilityMeasure_map w.measurable.aemeasurable
  refine ⟨⟨_,g⟩,?_⟩
  intro F h
  change (∫ ω,F ω ∂π.map (write t))=_
  rw [integral_map w.measurable.aemeasurable h.measurable.aestronglyMeasurable]
  exact Measure.integral_compProd (μ:=(μ:Measure _)) (κ:=η) (f:=fun z=>F (write t z))
    ((h.comp w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem Advance.keep (p:Advance μ ν u t κ) [IsMarkovKernel κ] (h:Continuous F)
    (d:∀ ω y,F (write t (ω,y))=F ω) :
    (∫ ω,F ω ∂(ν:Measure (Records X)))=∫ ω,F ω ∂(μ:Measure (Records X)) := by
  rw [p _ h]
  simp only [d,integral_const,probReal_univ,one_smul]

theorem Advance.mark (p:Advance μ ν u t (K (t-u))) (j:Kernels Q K a) (i:u≤t)
    (h:Continuous F) (d:∀ ω y,F (write t (ω,y))=F ω) (v:Continuous f) :
    (∫ ω,F ω*f (coord t ω) ∂(ν:Measure (Records X)))=
      ∫ ω,F ω*Q (t-u) f (coord u ω) ∂(μ:Measure (Records X)) := by
  rw [p (fun ω => F ω * f (coord t ω)) (h.mul (v.comp (coordCont t)))]
  simp_rw [d,written,integral_const_mul,(j.measures _ (sub_nonneg.mpr i)).integral _ _ v]
#print axioms nextRecord

end RealRestart.Transition

