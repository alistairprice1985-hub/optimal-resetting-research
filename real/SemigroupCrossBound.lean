import SemigroupStrategy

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

theorem Trades.bound (p:Trades π J Z a b G A R) (d:Decreasing π J Z) (h:0≤a) :
    (∫ ω,R ω ∂π)≤a := by
  letI: Nonempty QTime:=⟨⟨0,by simp⟩⟩
  obtain ⟨u,l⟩:=G.exists_le
  have m:MeasurableSet A:=d.ambient _ _ (p.tracks u l)
  have c:(fun _=>-a)≤value A a (Z u):=by
    intro ω
    have j:=d.nonnegative u ω
    simp only [value,Set.indicator]
    grind
  have q:=integral_mono (integrable_const _) (valueIntegrable (d.finite u) m a) c
  rw [integral_const,probReal_univ,one_smul] at q
  have v:=p.budget u l
  grind

theorem Decreasing.finiteBound (d:Decreasing π J Z) (i:0≤a) (h:a<b) (k:ℕ) (G:Finset QTime) :
    π.real {ω|Crosses (fun t=>Z t ω) a b k G} * ((k:ℝ)*(b-a)) ≤ a := by
  obtain ⟨A,R,p⟩:=d.strategy h G
  let E:Set Ω:={ω|Crosses (fun t=>Z t ω) a b k G}
  have m:MeasurableSet E:=measurableCrosses Z d.measurable a b k G
  have v:E.indicator (fun _=>(k:ℝ)*(b-a))≤R:=by
    intro ω
    by_cases y:ω∈E
    · rw [Set.indicator_of_mem y]
      exact p.count ω k y
    rw [Set.indicator_of_notMem y]
    simpa using p.count ω 0 trivial
  have q:=integral_mono ((integrable_const _).indicator m) p.finite v
  rw [integral_indicator_const _ m,smul_eq_mul] at q
  exact q.trans (p.bound d i)

theorem directedRealBound {E:Finset QTime→Set Ω} {z:ℝ} (d:Monotone E)
    (p:∀ G,π.real (E G)≤z) : π.real (⋃ G,E G)≤z := by
  have h:0≤z:=le_trans measureReal_nonneg (p ∅)
  apply ENNReal.toReal_le_of_le_ofReal h
  rw [d.measure_iUnion]
  exact iSup_le (fun G=>(ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h).mpr (p G))

theorem Decreasing.crossProb (d:Decreasing π J Z) (i:0≤a) (h:a<b) (n:ℕ) :
    π.real {ω|∃ G,Crosses (fun t=>Z t ω) a b (n+1) G} ≤ a/(((n+1:ℕ):ℝ)*(b-a)) := by
  rw [Set.setOf_exists]
  refine directedRealBound ?_ ?_
  · intro G H q ω v
    exact Crosses.mono v q
  intro G
  have u:0<((n+1:ℕ):ℝ)*(b-a):=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (sub_pos.mpr h)
  exact (le_div_iff₀ u).mpr (d.finiteBound i h _ _)

def BoundedCrossings (Z:QTime→ℝ) (a b:ℝ) := ∃ n:ℕ,∀ G,¬Crosses Z a b (n+1) G

theorem Decreasing.bounded (d:Decreasing π J Z) (i:0≤a) (h:a<b) :
    ∀ᵐ ω ∂π,BoundedCrossings (fun t=>Z t ω) a b := by
  rw [ae_iff]
  let D: Set Ω:={ω|¬BoundedCrossings (fun t=>Z t ω) a b}
  change π D=0
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! w
  have v:=mul_pos w (sub_pos.mpr h)
  obtain ⟨n,k⟩:=exists_nat_gt (a/(π.real D*(b-a)))
  have u:D⊆{ω|∃ G,Crosses (fun t=>Z t ω) a b (n+1) G}:=by
    intro ω y
    by_contra q
    exact y ⟨n,fun G z=>q ⟨G,z⟩⟩
  have c:=(measureReal_mono u (μ:=π)).trans (d.crossProb i h n)
  have l:=mul_pos (show (0:ℝ)<((n+1:ℕ):ℝ) from Nat.cast_pos.mpr (Nat.succ_pos _)) (sub_pos.mpr h)
  have b₀:=(le_div_iff₀ l).mp c
  have j:=((div_lt_iff₀ v).mp (lt_of_lt_of_le k (Nat.cast_le.mpr (Nat.le_succ _))))
  rw [mul_left_comm] at j
  exact (not_lt_of_ge b₀) j

#print axioms Decreasing.bounded

end RealRestart.Transition

