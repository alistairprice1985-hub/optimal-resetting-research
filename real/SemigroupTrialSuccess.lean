import SemigroupAtClock
import SemigroupSpliceHistory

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
variable {Ω Λ:Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
variable {π:Measure Ω} [IsProbabilityMeasure π] {ν:Measure Λ} [IsProbabilityMeasure ν]
variable {Z:ℝ→Ω→X} {Y:ℝ→Λ→X} {τ:Ω→ℝ} {σ:Λ→ℝ}
variable {K H:ℝ→Kernel X X} {Q R:ℝ→(X→ℝ)→X→ℝ} {q:ℝ→X→ℝ}
variable {r b s t u v z:ℝ} {a o x:X} {G:Finset ℝ} {F:Records X→ℝ}
variable {S T:ℝ→ℝ}

variable {E D:Type} [MeasurableSpace E] [MeasurableSpace D]
variable {μ:Measure E} [IsProbabilityMeasure μ] {ρ:Measure D} [IsProbabilityMeasure ρ]
variable {A:ℝ→E→X} {B:ℝ→D→X} {α:E→ℝ} {β:D→ℝ}
variable {d:E→ℝ×Ω×E} {d':D→ℝ×Ω×D} {k n m:ℕ}

def failure (τ:Ω→ℝ):Set (ℝ×Ω):={w|ringTime w.1<τ w.2}

def failureRate (r:ℝ) (π:Measure Ω) (τ:Ω→ℝ) :=
  ((expMeasure r).prod π).real (failure τ)

theorem failureMeasurable (m:Measurable τ) : MeasurableSet (failure τ) :=
  measurableSet_lt (ringMeasurable.comp measurable_fst) (m.comp measurable_snd)

theorem boundedSomewhere (π:Measure Ω) [IsProbabilityMeasure π] (τ:Ω→ℝ) :
    ∃ n:ℕ,0<π.real {ω|τ ω≤n} := by
  by_contra y
  have z (n:ℕ): π {ω|τ ω≤n}=0:=by
    rw [←measureReal_eq_zero_iff]
    exact le_antisymm (not_lt.mp (fun i=>y ⟨n,i⟩)) measureReal_nonneg
  have d:(⋃ n:ℕ,{ω|τ ω≤n})=univ:=by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨n,h⟩:=exists_nat_gt (τ ω)
    exact mem_iUnion.mpr ⟨n,h.le⟩
  have b:=measure_iUnion_null z
  rw [d,measure_univ] at b
  exact one_ne_zero b

theorem failureSmall (i:0<r) (π:Measure Ω) [IsProbabilityMeasure π] (m:Measurable τ) :
    failureRate r π τ<1 := by
  letI:=isProbabilityMeasure_expMeasure i
  obtain ⟨n,y⟩:=boundedSomewhere π τ
  have h:Ioi (n:ℝ) ×ˢ {ω|τ ω≤n} ⊆ (failure τ)ᶜ:=by
    rintro ⟨b,ω⟩ ⟨k,g⟩
    have u:(n:ℝ)<b:=k
    have l:0<b:=(Nat.cast_nonneg _).trans_lt u
    change ¬ringTime b<τ ω
    rw [ringTime,if_pos l]
    exact not_lt.mpr (le_trans g u.le)
  have d:=measureReal_mono (μ:=(expMeasure r).prod π) h
  rw [measureReal_prod_prod,expTail i (Nat.cast_nonneg _),measureReal_compl (failureMeasurable m),
    probReal_univ] at d
  exact sub_pos.mp ((mul_pos (Real.exp_pos _) y).trans_le d)

def asPair (d:E→ℝ×Ω×E) (e:E):=(((d e).1,(d e).2.1),(d e).2.2)

def IndependentAttempts (r:ℝ) (π:Measure Ω) (μ:Measure E) (d:E→ℝ×Ω×E) :=
  MeasurePreserving (asPair d) μ (((expMeasure r).prod π).prod μ)

theorem IndependentAttempts.measurable (u:IndependentAttempts r π μ d) :
    Measurable d :=
  u.1.fst.fst.prodMk (u.1.fst.snd.prodMk u.1.snd)

#print axioms failureSmall

end RealRestart.Transition

