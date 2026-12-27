import SemigroupRecords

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

/-- The test only reads coordinates at sampled, nonnegative times up to s. -/
def Uses (G:Finset ℝ) (s:ℝ) (F:Records X→ℝ) :=
  ∀ ω η:Records X,(∀ t:ℝ,t∈G → 0≤t → t≤s → coord t ω=coord t η) → F ω=F η

theorem Uses.weaken (v:Uses G s F) (d:∀ t:ℝ,t∈G → 0≤t → t≤s → t∈D) :
    Uses D s F :=
  fun ω η h=>v ω η (fun t i j k=>h t (d t i j k) j k)

theorem Uses.unchanged (v:Uses G s F) (i:s<t) (ω:Records X) (y:X) :
    F (write t (ω,y))=F ω :=
  v _ _ (fun _ _ _ k=>Transition.unchanged _ _ (lt_of_le_of_lt k i).ne)

/-- Finite-dimensional Markov equations, in continuous weak form. -/
def Good (Q:ℝ→(X→ℝ)→X→ℝ) (x:X) (G:Finset ℝ) (μ:ProbabilityMeasure (Records X)) :=
  (∀ f:X→ℝ,Continuous f → (∫ ω,f (coord 0 ω) ∂(μ:Measure (Records X)))=f x) ∧
   ∀ s t:ℝ,s∈G → t∈G → 0≤s → s≤t → ∀ F:Records X→ℝ,Continuous F → Uses G s F →
    ∀ f:X→ℝ,Continuous f → (∫ ω,F ω*f (coord t ω) ∂(μ:Measure (Records X)))=
      ∫ ω,F ω*Q (t-s) f (coord s ω) ∂(μ:Measure (Records X))

theorem Good.shrink (v:Good Q x G μ) (d:∀ t:ℝ,t∈D → 0≤t → t∈G) : Good Q x D μ :=
  ⟨v.1,fun s t i j l k _ h e _ g=>v.2 s t (d _ i l) (d _ j (l.trans k)) l k
    _ h (e.weaken (fun _ a b _=>d _ a b)) _ g⟩

theorem firstGrid (j:Kernels Q K a) (x:X) :
    ∃ μ,Good Q x {0} μ := by
  let ω:Records X:=fun _=>x
  refine ⟨⟨Measure.dirac ω,inferInstance⟩,?_,?_⟩
  · intro f h
    change (∫ η,f (coord 0 η) ∂Measure.dirac ω)=_
    rw [integral_dirac]
    rfl
  intro s t hs ht i k F h u f g
  rw [Finset.mem_singleton.mp hs,Finset.mem_singleton.mp ht,sub_self,j.initial _ g]

theorem Advance.integrate {κ:Kernel X X} (p:Advance μ ν u t κ) [IsMarkovKernel κ]
    (i:s<t) (l:h<t) (e:Continuous F) (w:Uses G s F) (g:Continuous f) :
    (∫ ω,F ω*f (coord h ω) ∂(ν:Measure (Records X)))=
      ∫ ω,F ω*f (coord h ω) ∂(μ:Measure (Records X)) := by
  apply p.keep (F:=fun ω=>F ω*f (coord h ω)) (e.mul (g.comp (coordCont _)))
  intro ω y
  rw [w.unchanged i,unchanged ω y l.ne]

theorem Good.extend (j:Kernels Q K a) (v:Good Q x G μ) (i:u∈G) (l:0≤u)
    (z:∀ y∈G,y≤u) (b:u<t) : ∃ ν,Good Q x (insert t G) ν := by
  letI: IsMarkovKernel (K (t-u)):=(j.measures _ (sub_nonneg.mpr b.le)).toIsMarkovKernel
  obtain ⟨ν,p⟩:=nextRecord μ u t (K (t-u))
  refine ⟨ν,?_,?_⟩
  · intro f g
    refine Eq.trans (p.keep (F:=fun ω=>f (coord 0 ω)) (g.comp (coordCont _)) ?_) (v.1 _ g)
    intro ω y
    exact congrArg f (unchanged ω y (lt_of_le_of_lt l b).ne)
  intro s h hs hh q k F e w f g
  rcases k.eq_or_lt with rfl|k
  · rw [sub_self,j.initial _ g]
  have r:h≤t:=by
    rcases Finset.mem_insert.mp hh with rfl|d
    · exact le_rfl
    exact le_trans (z _ d) b.le
  have m:s<t:=k.trans_le r
  have d:s∈G:=(Finset.mem_insert.mp hs).resolve_left m.ne
  have w₀:Uses G s F:=w.weaken (fun _ y _ a₀=>
    (Finset.mem_insert.mp y).resolve_left (lt_of_le_of_lt a₀ m).ne)
  rw [p.integrate m m e w₀ ((j.op _ (sub_nonneg.mpr k.le)).continuous _ g)]
  rcases Finset.mem_insert.mp hh with rfl|d'
  · have i₀:=z s d
    rw [p.mark j b.le e (w.unchanged m) g,
      v.2 s u d i q i₀ _ e w₀ _ ((j.op _ (sub_nonneg.mpr b.le)).continuous _ g),
      ←j.compose _ _ (sub_nonneg.mpr b.le) (sub_nonneg.mpr i₀) _ g,sub_add_sub_cancel]
  rw [p.integrate m (lt_of_le_of_lt (z _ d') b) e w₀ g]
  exact v.2 s h d d' q k.le _ e w₀ _ g

#print axioms Good.extend

end RealRestart.Transition

