import SemigroupDownward

noncomputable section
namespace RealRestart.Transition
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
open MeasureTheory Set
open scoped ENNReal
variable {X:Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {P:(X→ℝ)→X→ℝ} {f g:X→ℝ}

open Filter Topology
variable {Ω:Type} [MeasurableSpace Ω] {π:Measure Ω}
variable {a b:ℝ} {n k:ℕ}

variable {G D:Finset QTime} {J:QTime→MeasurableSpace Ω} {Z:QTime→Ω→ℝ} {i j t u:QTime}

open scoped Classical
variable {A B:Set Ω} {R ξ:Ω→ℝ}

variable [IsProbabilityMeasure π]

theorem Decreasing.avoidance (p:Decreasing π J Z) (u:QTime) (h:0<b) :
    ∀ᵐ ω ∂π,b≤Z u ω → ∃ ε:ℝ,0<ε ∧ ∀ t:QTime,t≤u → ε<Z t ω := by
  rw [ae_iff]
  let D:Set Ω:={ω|¬ (b≤Z u ω → ∃ ε:ℝ,0<ε ∧ ∀ t:QTime,t≤u → ε<Z t ω)}
  change π D=0
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! k
  let a:=π.real D*b/2
  have w:=mul_pos k h
  have i:0<a:=half_pos w
  let E (G:Finset QTime):=dip Z a (G.filter (· ≤ u)) ∩ {ω|b≤Z u ω}
  have g:Monotone E:=by
    intro G H z
    exact Set.inter_subset_inter (dipMono Z a (Finset.filter_subset_filter _ z)) Set.Subset.rfl
  have y:D⊆⋃ G,E G:=by
    intro ω v
    have j:b≤Z u ω:=by
      by_contra d
      exact v (fun e=>False.elim (d e))
    have l:∃t:QTime,t≤u ∧ Z t ω≤a:=by
      by_contra! d
      exact v (fun _=>⟨a,i,d⟩)
    obtain ⟨t,f,z⟩:=l
    exact Set.mem_iUnion.mpr ⟨{t},⟨t,by simp [f],z⟩,j⟩
  have m:=(measureReal_mono y (μ:=π)).trans
    (directedRealBound g (fun G=>p.dipBound (G:=G.filter (· ≤ u)) i.le h u
      (fun q d=>(Finset.mem_filter.mp d).2)))
  exact (not_lt_of_ge ((le_div_iff₀ h).mp m)) (half_lt_self w)

theorem Decreasing.separated (p:Decreasing π J Z) :
    ∀ᵐ ω ∂π,∀ u:QTime,0<Z u ω → ∃ ε:ℝ,0<ε ∧ ∀ t:QTime,t≤u → ε<Z t ω := by
  rw [ae_all_iff]
  intro u
  have y:∀ᵐ ω ∂π,∀b:ℚ,0<(b:ℝ) → (b:ℝ)≤Z u ω →
      ∃ ε:ℝ,0<ε ∧ ∀ t:QTime,t≤u → ε<Z t ω:=by
    rw [ae_all_iff]
    intro b
    rw [ae_all_iff]
    exact p.avoidance u
  filter_upwards [y] with ω v k
  obtain ⟨q,i,g⟩:=exists_rat_btwn k
  exact v q i g.le

#print axioms Decreasing.separated

end RealRestart.Transition

