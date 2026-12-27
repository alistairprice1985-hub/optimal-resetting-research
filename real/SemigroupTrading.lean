import SemigroupUpcross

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

/-- Nonnegative supermartingale in its event-integral formulation.
    The filtration only has to be supplied on nonnegative rational times. -/
structure Decreasing (π:Measure Ω) (J:QTime→MeasurableSpace Ω) (Z:QTime→Ω→ℝ) : Prop where
  growing : Monotone J
  ambient : ∀ t,J t≤(inferInstance:MeasurableSpace Ω)
  adapted : ∀ t,Measurable[J t] (Z t)
  finite : ∀ t,Integrable (Z t) π
  nonnegative : ∀ t ω,0≤Z t ω
  super : ∀ i j:QTime,i≤j → ∀ A,MeasurableSet[J i] A →
    (∫ ω in A,Z j ω ∂π)≤∫ ω in A,Z i ω ∂π

def sell (A:Set Ω) (b:ℝ) (ξ:Ω→ℝ) := A ∩ {ω|b≤ξ ω}
def hold (A:Set Ω) (a b:ℝ) (ξ:Ω→ℝ) := (A ∩ {ω|ξ ω<b}) ∪ {ω|ξ ω≤a}
def profit (A:Set Ω) (a b:ℝ) (ξ:Ω→ℝ) := (sell A b ξ).indicator (fun _=>b-a)
def value (A:Set Ω) (a:ℝ) (ξ:Ω→ℝ) := A.indicator (fun ω=>ξ ω-a)
def extra (A:Set Ω) (a b:ℝ) := A.indicator (fun _=>b-a)

/-- Sell at the upper level or buy at the lower level. The realized
    profit is credited only up to the width of the interval. -/
theorem tradeBound (h:a<b) (A:Set Ω) (ξ:Ω→ℝ) :
    (fun ω=>profit A a b ξ ω + value (hold A a b ξ) a ξ ω)≤value A a ξ := by
  intro ω
  change profit A a b ξ ω + value (hold A a b ξ) a ξ ω≤value A a ξ ω
  simp only [profit,value,Set.indicator,sell,hold,mem_inter_iff,mem_union,mem_setOf_eq]
  grind

theorem profitNN (h:a<b) (A:Set Ω) (ξ:Ω→ℝ) : 0≤profit A a b ξ :=
  Set.indicator_nonneg (fun _ _=>sub_nonneg.mpr h.le)

theorem extraBound (h:a<b) (A:Set Ω) (ξ:Ω→ℝ) (ω:Ω) :
    extra A a b ω≤profit A a b ξ ω+extra (hold A a b ξ) a b ω := by
  simp only [extra,profit,Set.indicator,sell,hold,mem_inter_iff,mem_union,mem_setOf_eq]
  grind

theorem sellMeasurable (g:MeasurableSet A) (m:Measurable ξ) (b:ℝ) :
    MeasurableSet (sell A b ξ) := g.inter (measurableSet_le measurable_const m)

theorem holdMeasurable (g:MeasurableSet A) (m:Measurable ξ) (a b:ℝ) :
    MeasurableSet (hold A a b ξ) :=
  (g.inter (measurableSet_lt m measurable_const)).union (measurableSet_le m measurable_const)

theorem Decreasing.measurable (p:Decreasing π J Z) (t:QTime) : Measurable (Z t) :=
  (p.adapted _).mono (p.ambient _) le_rfl

theorem Decreasing.hold (p:Decreasing π J Z) (d:MeasurableSet[J t] A) (a b:ℝ) :
    MeasurableSet[J t] (Transition.hold A a b (Z t)) :=
  @holdMeasurable Ω (J t) _ _ d (p.adapted _) a b

variable [IsProbabilityMeasure π]

theorem valueIntegrable (v:Integrable ξ π) (d:MeasurableSet A) (a:ℝ) :
    Integrable (value A a ξ) π := (v.sub (integrable_const _)).indicator d

theorem profitIntegrable (v:Measurable ξ) (d:MeasurableSet A) (a b:ℝ) :
    Integrable (profit A a b ξ) π := (integrable_const _).indicator (sellMeasurable d v _)

theorem Decreasing.mark (p:Decreasing π J Z) (d:MeasurableSet[J t] A) (k:t≤u) (a:ℝ) :
    (∫ ω,value A a (Z u) ω ∂π)≤∫ ω,value A a (Z t) ω ∂π := by
  have v:=p.ambient _ _ d
  unfold value
  rw [integral_indicator v,integral_indicator v,
    integral_sub (p.finite u).integrableOn (integrable_const _),
    integral_sub (p.finite t).integrableOn (integrable_const _)]
  exact sub_le_sub (p.super _ _ k _ d) le_rfl

/-- Invariants of the greedy upcrossing strategy on a finite set of times. -/
structure Trades (π:Measure Ω) (J:QTime→MeasurableSpace Ω) (Z:QTime→Ω→ℝ)
    (a b:ℝ) (G:Finset QTime) (A:Set Ω) (R:Ω→ℝ) : Prop where
  tracks : ∀ u:QTime,(∀ t∈G,t≤u) → MeasurableSet[J u] A
  finite : Integrable R π
  count : ∀ ω k,Crosses (fun t=>Z t ω) a b k G → (k:ℝ)*(b-a)≤R ω
  openTrade : ∀ ω k,Pending (fun t=>Z t ω) a b k G → ((k+1:ℕ):ℝ)*(b-a)≤R ω+extra A a b ω
  budget : ∀ u:QTime,(∀ t∈G,t≤u) →
    (∫ ω,R ω ∂π)+(∫ ω,value A a (Z u) ω ∂π)≤0

#print axioms tradeBound
#print axioms Decreasing.mark

end RealRestart.Transition

