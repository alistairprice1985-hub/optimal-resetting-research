import SemigroupRegularize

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

variable {σ:Ω→ℝ} {E:Set Ω} {h:ℝ}

/-- A finite stopping time for the natural history. -/
def Stopping (Y:ℝ→Ω→X) (σ:Ω→ℝ) :=
  (∀ω,0≤σ ω) ∧ ∀t:ℝ,MeasurableSet[past Y t] {ω|σ ω≤t}

/-- Events in the history through a stopping time. -/
def Known (Y:ℝ→Ω→X) (σ:Ω→ℝ) (E:Set Ω) :=
  ∀t:ℝ,MeasurableSet[past Y t] (E ∩ {ω|σ ω≤t})

def roundedIndex (σ:Ω→ℝ) (h:ℝ) (ω:Ω) := ⌈σ ω/h⌉₊
def rounded (Y:ℝ→Ω→X) (σ:Ω→ℝ) (h t:ℝ) (ω:Ω) := Y ((roundedIndex σ h ω:ℝ)*h+t) ω

theorem Stopping.known (v:Stopping Y σ) : Known Y σ Set.univ := by
  intro t
  rw [Set.univ_inter]
  exact v.2 t

theorem Known.cell (v:Known Y σ E) (i:0<h) (k:ℕ) :
    MeasurableSet[past Y (k*h)] (E ∩ {ω|roundedIndex σ h ω=k}) := by
  have y (n:ℕ): E ∩ {ω|roundedIndex σ h ω≤n}=E ∩ {ω|σ ω≤n*h}:=by
    ext
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,roundedIndex,Nat.ceil_le,div_le_iff₀ i]
  cases k with
  | zero =>
    rw [show E ∩ {ω|roundedIndex σ h ω=0}=E ∩ {ω|roundedIndex σ h ω≤0} by simp,y]
    exact v _
  | succ n =>
    have e: E ∩ {ω|roundedIndex σ h ω=n+1}=(E ∩ {ω|roundedIndex σ h ω≤n+1}) \
        (E ∩ {ω|roundedIndex σ h ω≤n}):=by
      ext ω
      change (ω∈E ∧ roundedIndex σ h ω=n+1) ↔
        (ω∈E ∧ roundedIndex σ h ω≤n+1) ∧ ¬(ω∈E ∧ roundedIndex σ h ω≤n)
      grind
    rw [e,y,y]
    have b:(n:ℝ)*h≤((n+1:ℕ):ℝ)*h:=mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ _)) i.le
    exact (v _).diff (pastMonotone Y b _ (v _))

theorem Known.cellMeasurable (v:Known Y σ E) (m:∀t,Measurable (Y t)) (i:0<h) (k:ℕ) :
    MeasurableSet (E ∩ {ω|roundedIndex σ h ω=k}) :=
  (pastLe m _).trans (cylinderLe Y _) _ (v.cell i k)

theorem Stopping.roundedMeasurable (v:Stopping Y σ) (m:∀t,Measurable (Y t)) (i:0<h) (t:ℝ) :
    Measurable (rounded Y σ h t) := by
  intro D d
  have e:rounded Y σ h t ⁻¹' D=⋃k:ℕ,({ω|roundedIndex σ h ω=k} ∩ Y (k*h+t) ⁻¹' D):=by
    ext ω
    simp [rounded]
  rw [e]
  apply MeasurableSet.iUnion
  intro k
  have b:=v.known.cellMeasurable m i k
  rw [Set.univ_inter] at b
  exact b.inter (m _ d)

#print axioms Stopping.roundedMeasurable

end RealRestart.Transition

