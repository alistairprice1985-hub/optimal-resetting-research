import SemigroupStoppedPath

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

open scoped Classical
variable {S:ℝ→ℝ}

variable {Ω:Type} [MeasurableSpace Ω] {π:Measure Ω} {Y:ℝ→Ω→X}

def bundle (Y:ℝ→Ω→X) (ω:Ω) : Records X := fun t=>Y t ω

def Tested (π:Measure Ω) (Y:ℝ→Ω→X) (Q:ℝ→(X→ℝ)→X→ℝ) :=
  ∀ s t:ℝ,0≤s → s≤t → ∀ G:Finset ℝ, ∀ F:Records X→ℝ, Continuous F → Uses G s F →
    ∀ f:X→ℝ, Continuous f →
    (∫ ω,F (bundle Y ω)*f (Y t ω) ∂π)=∫ ω,F (bundle Y ω)*Q (t-s) f (Y s ω) ∂π

theorem TailLaw.tested (j:TailLaw Q K a x μ S) :
    Tested (μ:Measure (Records X)) (trajectory a x) Q := by
  intro s t i k G F e p f h
  have u:∀ᵐ ω ∂(μ:Measure (Records X)),∀ q:↥G,0≤(q:ℝ) →
      trajectory a x q ω=coord q ω:=by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    exact fun v=>j.correctedPath v
  have d:∀ᵐ ω ∂(μ:Measure (Records X)), F (bundle (trajectory a x) ω)=F ω:=by
    filter_upwards [u] with ω w
    exact p _ _ (fun q b v _=>w ⟨q,b⟩ v)
  have r:=(j.moments (insert s (insert t G))).2 s t (by simp) (by simp) i k _ e
    (p.weaken (fun _ v _ _=>by simp [v])) _ h
  refine Eq.trans ?_ (r.trans ?_)
  · apply integral_congr_ae
    filter_upwards [d,j.correctedPath (i.trans k)] with ω q y
    exact congrArg₂ (·*·) q (congrArg f y)
  apply integral_congr_ae
  filter_upwards [d,j.correctedPath i] with ω q y
  exact congrArg₂ (·*·) q.symm (congrArg (Q (t-s) f) y.symm)

/-- Natural history of all observations at times in [0,s]. -/
def past (Y:ℝ→Ω→X) (s:ℝ) : MeasurableSpace Ω :=
  ⨆ u:↥(Set.Icc 0 s),MeasurableSpace.comap (Y u) inferInstance

/-- A generating π-system. Its events are zeros of continuous tests
    with finite time support. -/
def cylinders (Y:ℝ→Ω→X) (s:ℝ) : Set (Set Ω) :=
  {E|∃ G:Finset ℝ, ∃ F:Records X→ℝ,Continuous F ∧ Uses G s F ∧
     Measurable (fun ω=>F (bundle Y ω)) ∧ E={ω|F (bundle Y ω)=0}}

theorem cylinderPi (Y:ℝ→Ω→X) (s:ℝ) : IsPiSystem (cylinders Y s) := by
  rintro A ⟨G,F,e,p,m,rfl⟩ B ⟨D,H,d,q,n,rfl⟩ _
  have l:Uses (G∪D) s F:=p.weaken (fun _ b _ _=>Finset.mem_union.mpr (.inl b))
  have r:Uses (G∪D) s H:=q.weaken (fun _ b _ _=>Finset.mem_union.mpr (.inr b))
  refine ⟨G∪D,fun ω=>max |F ω| |H ω|,e.abs.max d.abs,?_,(continuous_abs.measurable.comp m).max (continuous_abs.measurable.comp n),?_⟩
  · intro ω η k
    exact congrArg₂ max (congrArg abs (l _ _ k)) (congrArg abs (r _ _ k))
  ext ω
  change (F (bundle Y ω)=0 ∧ H (bundle Y ω)=0) ↔ max |F (bundle Y ω)| |H (bundle Y ω)|=0
  constructor
  · rintro ⟨g,w⟩;rw [g,w,abs_zero,max_self]
  intro g
  exact ⟨abs_eq_zero.mp (le_antisymm ((max_le_iff.mp g.le).1) (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm ((max_le_iff.mp g.le).2) (abs_nonneg _))⟩

theorem cylinderLe (Y:ℝ→Ω→X) (s:ℝ) : MeasurableSpace.generateFrom (cylinders Y s)≤
    (inferInstance:MeasurableSpace Ω) := by
  apply MeasurableSpace.generateFrom_le
  rintro A ⟨G,F,e,p,m,rfl⟩
  exact m (measurableSet_singleton _)

theorem pastLe (m:∀ t:ℝ,Measurable (Y t)) (s:ℝ) :
    past Y s≤MeasurableSpace.generateFrom (cylinders Y s) := by
  unfold past
  refine iSup_le ?_
  intro u
  apply measurable_iff_comap_le.mp
  rw [BorelSpace.measurable_eq (α:=X)]
  apply Measurable.of_le_map
  apply MeasurableSpace.generateFrom_le
  intro U h
  change MeasurableSet[MeasurableSpace.generateFrom (cylinders Y s)] (Y u ⁻¹' U)
  have d:IsClosed Uᶜ:=(show IsOpen U from h).isClosed_compl
  by_cases n:Uᶜ.Nonempty
  · have y:MeasurableSet[MeasurableSpace.generateFrom (cylinders Y s)] (Y u ⁻¹' Uᶜ):=by
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨{u.val},fun ω=>Metric.infDist (coord u ω) Uᶜ,
        (Metric.continuous_infDist_pt _).comp (coordCont _),?_,
        (Metric.continuous_infDist_pt _).measurable.comp (m u),?_⟩
      · intro ω η w
        exact congrArg (fun y=>Metric.infDist y Uᶜ) (w _ (by simp) u.property.1 u.property.2)
      ext ω
      exact d.mem_iff_infDist_zero n
    simpa only [Set.preimage_compl,compl_compl] using y.compl
  have b:U=Set.univ:=Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp n)
  rw [b,Set.preimage_univ]
  exact @MeasurableSet.univ Ω _

#print axioms TailLaw.tested
#print axioms pastLe

end RealRestart.Transition

