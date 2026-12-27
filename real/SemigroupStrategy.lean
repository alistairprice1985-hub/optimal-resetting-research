import SemigroupTrading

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

theorem noTrade (π:Measure Ω) (J:QTime→MeasurableSpace Ω) (Z:QTime→Ω→ℝ) (a b:ℝ) :
    Trades π J Z a b ∅ ∅ (fun _=>0) := by
  refine ⟨fun t _=>@MeasurableSet.empty Ω (J t),integrable_zero _ _ _,?_,?_,?_⟩
  · intro ω k p
    cases k with
    | zero => simp
    | succ n => simp [Crosses] at p
  · intro ω k p
    simp [Pending] at p
  intro u _
  simp [value]

theorem Trades.next (p:Trades π J Z a b G A R) (h:a<b) (d:Decreasing π J Z) (y:∀ u∈G,u<t) :
    Trades π J Z a b (insert t G) (hold A a b (Z t)) (fun ω=>R ω+profit A a b (Z t) ω) := by
  have l:∀ u∈G,u≤t:=fun u g=>(y u g).le
  have m:=p.tracks t l
  have f:MeasurableSet A:=d.ambient _ _ m
  have v:=profitIntegrable (π:=π) (d.measurable t) f a b
  have w:=d.hold m a b
  have e:MeasurableSet (hold A a b (Z t)):=d.ambient _ _ w
  refine ⟨fun u q=>d.growing (q t (Finset.mem_insert_self _ _)) _ w,p.finite.add v,?_,?_,?_⟩
  · intro ω k j
    have b₀:0≤profit A a b (Z t) ω:=profitNN h _ _ _
    cases k with
    | zero =>
      exact le_trans (p.count ω 0 trivial) (le_add_of_nonneg_right b₀)
    | succ n =>
      rcases j.last y with r|⟨r,u⟩
      · exact le_trans (p.count ω _ r) (le_add_of_nonneg_right b₀)
      have c:=p.openTrade ω _ r
      change b≤Z t ω at u
      simp only [profit,sell,extra,Set.indicator,mem_inter_iff,mem_setOf_eq,u,and_true] at c ⊢
      exact c
  · intro ω k j
    have q:=extraBound h A (Z t) ω
    rcases j.last y with r|⟨r,u⟩
    · rw [add_assoc]
      exact le_trans (p.openTrade ω _ r) (add_le_add le_rfl q)
    have c:=p.count ω _ r
    have b₀:0≤profit A a b (Z t) ω:=profitNN h _ _ _
    have g:ω∈hold A a b (Z t):=Or.inr u
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,extra,Set.indicator_of_mem g]
    exact add_le_add (c.trans (le_add_of_nonneg_right b₀)) le_rfl
  intro u q
  have k:=q t (Finset.mem_insert_self _ _)
  have b₀:=valueIntegrable (d.finite t) f a
  have b₁:=valueIntegrable (d.finite t) e a
  have i:=integral_mono (v.add b₁) b₀ (tradeBound h _ _)
  simp only [Pi.add_apply] at i
  rw [integral_add v b₁] at i
  rw [integral_add p.finite v,add_assoc]
  exact le_trans (add_le_add le_rfl (le_trans (add_le_add le_rfl (d.mark w k a)) i)) (p.budget t l)

theorem Decreasing.strategy (p:Decreasing π J Z) (h:a<b) (G:Finset QTime) :
    ∃ A R,Trades π J Z a b G A R := by
  induction G using Finset.induction_on_max with
  | h0 => exact ⟨_,_,noTrade _ _ _ _ _⟩
  | step t G y ih =>
    obtain ⟨A,R,w⟩:=ih
    exact ⟨_,_,w.next h p y⟩

#print axioms Decreasing.strategy

end RealRestart.Transition

