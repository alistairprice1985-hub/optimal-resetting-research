import SemigroupAfterStop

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

/-- Right-continuity makes evaluation at a random nonnegative time measurable.
    The coordinate sigma algebra need only see times up to a fixed horizon. -/
theorem measurableEval {F:ℝ→Ω→X} {u:Ω→ℝ} {T:ℝ}
    (d:Measurable u) (b:∀ω,0≤u ω) (m:∀t,0≤t → t≤T → Measurable (F t))
    (c:∀ω,Cadlag (fun t=>F t ω)) (k:0≤T) :
    Measurable (fun ω=>F (min T (u ω)) ω) := by
  let G (h:ℝ) (ω:Ω):=F (min T ((roundedIndex u h ω:ℝ)*h)) ω
  have l (h:ℝ) (i:0<h):Measurable (G h):=by
    intro D v
    let C (n:ℕ):={ω|roundedIndex u h ω=n}
    have y:G h ⁻¹' D=⋃ n:ℕ,C n ∩ (F (min T (n*h)) ⁻¹' D):=by ext ω;simp [C,G]
    rw [y]
    apply MeasurableSet.iUnion
    intro n
    have z:Measurable (roundedIndex u h):=by
      apply measurable_of_Iic
      intro x
      simp only [Set.preimage,Set.mem_Iic,roundedIndex,Nat.ceil_le,div_le_iff₀ i]
      exact measurableSet_le d measurable_const
    exact (z (measurableSet_singleton _)).inter
      (m _ (le_min k (mul_nonneg (Nat.cast_nonneg _) i.le)) (min_le_left _ _) v)
  apply measurable_of_tendsto_metrizable' (f:=fun n=>G (meshWidth n)) atTop
    (fun n=>l _ (meshPositive n))
  rw [tendsto_pi_nhds]
  intro ω
  by_cases y:u ω<T
  · rw [min_eq_right y.le]
    have q:Tendsto meshWidth atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    have r:=roundTends (c ω) (b ω) le_rfl
    simp only [add_zero] at r
    apply r.congr'
    filter_upwards [q.eventually (gt_mem_nhds (sub_pos.mpr y))] with n e
    have i:meshWidth n<T-u ω:=e
    have h:= (roundBounds (meshPositive n) (b ω)).2
    unfold G roundedIndex
    rw [min_eq_right (by grind)]
  have h:T≤u ω:=le_of_not_gt y
  rw [min_eq_left h]
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  unfold G roundedIndex
  rw [min_eq_left (h.trans (roundBounds (meshPositive n) (b ω)).1)]

theorem Stopping.currentKnown (v:Stopping Y σ) (c:∀ω,Cadlag (fun t=>Y t ω))
    {D:Set X} (u:MeasurableSet D) :
    Known Y σ ((fun ω=>Y (σ ω) ω) ⁻¹' D) := by
  intro t
  letI:MeasurableSpace Ω:=past Y t
  by_cases i:0≤t
  · have y:Measurable[past Y t] (fun ω=>min t (σ ω)):=by
      apply measurable_of_Iic
      intro x
      by_cases h:t≤x
      · rw [show (fun ω=>min t (σ ω)) ⁻¹' Set.Iic x=Set.univ by
          ext ω;simp [h]]
        exact MeasurableSet.univ
      rw [show (fun ω=>min t (σ ω)) ⁻¹' Set.Iic x={ω|σ ω≤x} by
        ext ω;simp [h]]
      exact pastMonotone Y (le_of_not_ge h) _ (v.2 x)
    have m (s:ℝ) (b:0≤s) (k:s≤t):Measurable[past Y t] (Y s):=
      (present Y b).mono (pastMonotone Y k) le_rfl
    have f:=measurableEval y (fun ω=>le_min i (v.1 ω)) m c i
    have e:(fun ω=>Y (σ ω) ω) ⁻¹' D ∩ {ω|σ ω≤t}=
        (fun ω=>Y (min t (min t (σ ω))) ω) ⁻¹' D ∩ {ω|σ ω≤t}:=by
      ext ω
      by_cases a:σ ω≤t <;> simp [a]
    rw [e]
    exact (f u).inter (v.2 t)
  have b:{ω|σ ω≤t}=∅:=Set.eq_empty_of_forall_notMem (fun ω h=>i ((v.1 ω).trans h))
  rw [b,Set.inter_empty]
  exact MeasurableSet.empty

#print axioms Stopping.currentKnown

end RealRestart.Transition

