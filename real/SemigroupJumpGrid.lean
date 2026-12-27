import SemigroupRare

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

def jumpGrid (Y:ℝ→Ω→X) (A D:Set X) (L:ℝ) (n:ℕ) : Set Ω :=
  let h:=L/(n:ℝ)
  ⋃ k∈Finset.range n, Y (k*h) ⁻¹' A ∩ Y (k*h+h) ⁻¹' D

theorem gridBound (j:Tested π Y Q) (p:Kernels Q K a) (m:∀ t,Measurable (Y t))
    (u:IsOpen A) (v:IsOpen D) (w:Rare Q A D) (b:0<ε) (i:0<L) :
    ∀ᶠ n:ℕ in atTop,π.real (jumpGrid Y A D L n)≤L*ε := by
  obtain ⟨δ,r,z⟩:=rareStep j p m u v w b
  have y:=tendsto_const_div_atTop_nhds_zero_nat L
  filter_upwards [eventually_gt_atTop 0,y.eventually (gt_mem_nhds r)] with n hn k
  have f:0<(n:ℝ):=Nat.cast_pos.mpr hn
  let h:=L/(n:ℝ)
  have t:0<h:=div_pos i f
  have e:h≤δ:=le_of_lt k
  unfold jumpGrid
  apply (measureReal_biUnion_finset_le _ _).trans
  refine le_trans (Finset.sum_le_sum (fun m _=>z h t e (m*h)
    (mul_nonneg (Nat.cast_nonneg _) t.le))) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,
    show (n:ℝ)*h=L by rw [mul_comm];exact div_mul_cancel₀ _ f.ne']

theorem straddleGrid (i:0<t) (y:t≤n*h) :
    ∃k:ℕ,k<n ∧ (k:ℝ)*h<t ∧ t≤k*h+h := by
  induction n with
  | zero => simp at y;grind
  | succ n ih =>
    by_cases q:t≤n*h
    · obtain ⟨k,d,l,u⟩:=ih q
      exact ⟨k,Nat.lt_succ_of_lt d,l,u⟩
    rw [Nat.cast_succ,add_mul,one_mul] at y
    exact ⟨n,Nat.lt_succ_self _,lt_of_not_ge q,y⟩

theorem gridSees {ω:Ω} (c:Cadlag (fun t=>Y t ω)) (u:IsOpen A) (v:IsOpen D)
    (i:0<t) (g:t≤L) (l:Tendsto (fun t=>Y t ω) (𝓝[<] t) (𝓝 x)) (q:x∈A) (d:Y t ω∈D) :
    ∀ᶠ n:ℕ in atTop,ω∈jumpGrid Y A D L n := by
  obtain ⟨α,s,e⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (l (u.mem_nhds q))
  obtain ⟨β,r,h⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp
    (c.right _ i.le (v.mem_nhds d))
  have y:=tendsto_const_div_atTop_nhds_zero_nat L
  filter_upwards [eventually_gt_atTop 0,y.eventually (gt_mem_nhds (sub_pos.mpr s)),
    y.eventually (gt_mem_nhds (sub_pos.mpr r))] with n hn a b
  have f:0<(n:ℝ):=Nat.cast_pos.mpr hn
  let δ:=L/(n:ℝ)
  have j:(n:ℝ)*δ=L:=by rw [mul_comm];exact div_mul_cancel₀ _ f.ne'
  have a₀:δ<t-α:=a
  have b₀:δ<β-t:=b
  obtain ⟨k,z,k₁,k₂⟩:=straddleGrid i (g.trans j.ge)
  refine Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr z,
    e (show (k:ℝ)*δ∈Set.Ioo α t from ⟨by grind,k₁⟩),?_⟩⟩
  change Y (k*δ+δ) ω∈D
  rcases k₂.eq_or_lt with rfl|r₀
  · exact d
  exact h (show (k:ℝ)*δ+δ∈Set.Ioo t β from ⟨r₀,by grind⟩)

#print axioms gridSees

end RealRestart.Transition

