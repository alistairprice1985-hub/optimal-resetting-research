import SemigroupJumpGrid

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

variable {A D:Set X} {h ε L:ℝ} {n k:ℕ}

theorem eventuallyMeasure {E:ℕ→Set Ω} (b:0≤z) (h:∀ᶠ n:ℕ in atTop,π.real (E n)≤z) :
    π.real {ω|∀ᶠ n:ℕ in atTop,ω∈E n}≤z := by
  let F (m:ℕ):=⋂ n≥m,E n
  have k:Monotone F:=by
    intro n m u ω i
    exact Set.mem_iInter₂.mpr (fun x e=>Set.mem_iInter₂.mp i x (u.trans e))
  have e:{ω|∀ᶠ n:ℕ in atTop,ω∈E n}=⋃ m,F m:=by
    ext ω
    simp only [Set.mem_setOf_eq,eventually_atTop,Set.mem_iUnion,F,Set.mem_iInter]
  rw [e]
  apply ENNReal.toReal_le_of_le_ofReal b
  rw [k.measure_iUnion]
  apply iSup_le
  intro m
  obtain ⟨n,i,j⟩:=(h.and (eventually_ge_atTop m)).exists
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) b).mpr
  exact (measureReal_mono (fun _ v=>Set.mem_iInter₂.mp v n j) (μ:=π)).trans i

theorem gridNegligible (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (u:IsOpen A) (v:IsOpen D) (w:Rare Q A D) (i:0<L) :
    ∀ᵐ ω ∂π,¬(∀ᶠ n:ℕ in atTop,ω∈jumpGrid Y A D L n) := by
  rw [ae_iff]
  simp only [not_not]
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  let B:={ω|∀ᶠ n:ℕ in atTop,ω∈jumpGrid Y A D L n}
  by_contra! y
  have d:0<π.real B/2/L:=div_pos (half_pos y) i
  have g:=eventuallyMeasure (mul_nonneg i.le d.le) (gridBound j p m u v w d i)
  rw [mul_comm,div_mul_cancel₀ _ i.ne'] at g
  exact not_le_of_gt (half_lt_self y) g

def Avoids (A D:Set X) (W:ℝ→X) :=
  ∀t:ℝ,0<t → ∀x:X,Tendsto W (𝓝[<] t) (𝓝 x) → x∈A → W t∉D

theorem avoidsRare (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (u:IsOpen A) (v:IsOpen D) (w:Rare Q A D) (c:∀ω,Cadlag (fun t=>Y t ω)) :
    ∀ᵐ ω ∂π,Avoids A D (fun t=>Y t ω) := by
  have b:∀ᵐ ω ∂π,∀k:ℕ,¬(∀ᶠ n:ℕ in atTop,ω∈jumpGrid Y A D (k+1) n):=by
    rw [ae_all_iff]
    exact fun k=>gridNegligible j p m u v w (by positivity)
  filter_upwards [b] with ω y t i x d q e
  obtain ⟨k,h⟩:=exists_nat_gt t
  exact y k (gridSees (c ω) u v i (by grind) d q e)

#print axioms avoidsRare

end RealRestart.Transition

