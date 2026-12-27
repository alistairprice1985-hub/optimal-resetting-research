import SemigroupNoCross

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

/-- The off-diagonal pairs able to support jumps are outside every
    open rectangle with uniformly negligible first-order transition rate. -/
theorem jumpSupport (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (c:∀ω,Cadlag (fun t=>Y t ω)) :
    ∀ᵐ ω ∂π,∀A D:Set X,IsOpen A → IsOpen D → Rare Q A D → Avoids A D (fun t=>Y t ω) := by
  let I:={z:Set X × Set X|IsOpen z.1 ∧ IsOpen z.2 ∧ Rare Q z.1 z.2}
  let rect (z:↥I):=z.val.1 ×ˢ z.val.2
  have b:∀z,IsOpen (rect z):=fun z=>z.property.1.prod z.property.2.1
  obtain ⟨T,d,h⟩:=TopologicalSpace.isOpen_iUnion_countable _ b
  letI:Countable ↥T:=d.to_subtype
  have e:∀ᵐ ω ∂π,∀z:↥T,Avoids z.val.val.1 z.val.val.2 (fun t=>Y t ω):=by
    rw [ae_all_iff]
    intro z
    exact avoidsRare j p m z.val.property.1 z.val.property.2.1 z.val.property.2.2 c
  filter_upwards [e] with ω q A D u v w t i x k g f
  have y:(x,Y t ω)∈⋃ z∈T,rect z:=by
    rw [h]
    exact Set.mem_iUnion.mpr ⟨⟨(A,D),u,v,w⟩,g,f⟩
  obtain ⟨z,m,y⟩:=Set.mem_iUnion₂.mp y
  exact q ⟨z,m⟩ t i x k y.1 y.2

/-- Every actual discontinuity at positive time arrives at p and requires
    strictly positive reset rate. -/
def ResetJumps (r:ℝ) (p:X) (W:ℝ→X) :=
  ∀t:ℝ,0<t → ∀x:X,Tendsto W (𝓝[<] t) (𝓝 x) → x≠W t → 0<r ∧ W t=p

def LocalDiffusion (Q:ℝ→(X→ℝ)→X→ℝ) (r:ℝ) (p:X) :=
  ∀x y:X,x≠y → ¬(0<r ∧ y=p) → ∃A D:Set X,IsOpen A ∧ IsOpen D ∧ x∈A ∧ y∈D ∧ Rare Q A D

variable {r:ℝ} {o:X} {W:ℝ→X}

theorem jumps (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (c:∀ω,Cadlag (fun t=>Y t ω)) (l:LocalDiffusion Q r o) :
    ∀ᵐ ω ∂π,ResetJumps r o (fun t=>Y t ω) := by
  filter_upwards [jumpSupport j p m c] with ω h t i x k y
  by_contra g
  obtain ⟨A,D,u,v,b,d,w⟩:=l _ _ y g
  exact h A D u v w t i x k b d

theorem ResetJumps.continuous (h:ResetJumps 0 o W) (c:Cadlag W) :
    ContinuousOn W (Set.Ici 0) := by
  intro t i
  rcases (show 0≤t from i).eq_or_lt with rfl|i
  · exact continuousWithinAt_Ioi_iff_Ici.mp (c.right _ le_rfl)
  obtain ⟨x,l⟩:=c.left _ i
  have y:x=W t:=by
    by_contra z
    exact lt_irrefl _ (h _ i _ l z).1
  rw [y] at l
  exact (continuousAt_iff_continuous_left'_right'.mpr ⟨l,c.right _ i.le⟩).continuousWithinAt

#print axioms jumps
#print axioms ResetJumps.continuous

end RealRestart.Transition

