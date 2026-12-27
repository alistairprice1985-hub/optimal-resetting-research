import SemigroupVariance
import SemigroupSignatureReal

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open MeasureTheory ProbabilityTheory Prism.JunctionLink Arbor
variable {κ:ℝ → Kernel (Space c b d e) (Space c b d e)} {l:Lengths c b d e}
variable {w u v:ℝ→ℝ}

open Filter Topology
variable {H J : Arbor.Tree ℝ} {f:Space c b d e→ℝ}

variable {κ₀:ℝ→Kernel (Space c b d e) (Space c b d e)}
variable {g:Space c b d e→ℝ}

variable {Ω E:Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {π:Measure Ω} [IsProbabilityMeasure π] {μ:Measure E} [IsProbabilityMeasure μ]
variable {Z:ℝ→Ω→Space c b d e} {τ:Ω→ℝ} {D:E→ℝ×Ω×E}

variable {𝒯:ℝ→ℝ→Arbor.Tree ℝ→Arbor.Tree ℝ} {𝒰:ℝ→Arbor.Tree ℝ}
variable {𝒦:ℝ→ℝ→Kernel (Space c b d e) (Space c b d e)} {M:ℝ→ℝ}

variable {g₀:Medium w u v b c d e K}

theorem oneSidedDerivative {f g:ℝ→ℝ} (m:Short.D f g) (k:∀r:ℝ,0≤r → M r=f r)
    (i:0≤r) : RightSlope M r (g r) := by
  obtain ⟨a,j,z,⟨B,_,l⟩,u⟩:=m.jet r i
  have p:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h (C:ℝ):Tendsto (fun t=>g r+t*C) (𝓝[>] 0) (𝓝 (g r)):=by
    simpa using (p.mul_const C).const_add (g r)
  have y:∀ᶠ t in 𝓝[>] (0:ℝ),
      g r+t*(-B)≤(M (r+t)-M r)/t ∧ (M (r+t)-M r)/t≤g r+t*B:=by
    filter_upwards [eventually_mem_nhdsWithin,p.eventually (gt_mem_nhds j),
      p.eventually (gt_mem_nhds zero_lt_one)] with t b₀ b₁ b₂
    change 0<t at b₀
    change t<a at b₁
    change t<1 at b₂
    have v:=add_nonneg i b₀.le
    rw [k _ v,k _ i,u _ (by grind) b₁ v,add_sub_cancel_left,mul_div_cancel_left₀ _ b₀.ne']
    have e:=l 0 t le_rfl zero_le_one (by grind) b₂.le
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left e.1 b₀.le) _,
      add_le_add_right (mul_le_mul_of_nonneg_left e.2 b₀.le) _⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h (-B)) (h B)
    (y.mono (fun _ e=>e.1)) (y.mono (fun _ e=>e.2))

theorem physicalSlope (q:Result g₀ complete M) (i:0≤r) :
    ∃ m:ℝ,RightSlope M r m ∧
      (Short.Well M r → 0≤m ∧ (0<r → m=0)) := by
  obtain ⟨F,c₀,k⟩:=q.smooth
  refine ⟨(F r).d,oneSidedDerivative c₀.diff k i,?_⟩
  rintro ⟨b₀,a,j,u⟩
  refine c₀.diff.well ⟨b₀,a,j,?_⟩
  intro t y s₀ s₁
  have h:=u t y s₀ s₁
  rw [k _ i,k _ y] at h
  exact h

structure Dispersion (π:Measure Ω) (τ:Ω→ℝ) (M:ℝ→ℝ) (r:ℝ) : Prop
    extends RateSignature π τ M r where
  second : Integrable (fun ω=>τ ω^2) π
  variance : Integrable (fun ω=>(τ ω-M r)^2) π
  identity : ∀ m:ℝ,RightSlope M r m →
    (∫ ω,(τ ω-M r)^2 ∂π)=M r^2-2*m
  optimal : Short.Well M r → (∫ ω,(τ ω-M r)^2 ∂π)≤M r^2 ∧
    (0<r → (∫ ω,(τ ω-M r)^2 ∂π)=M r^2)

theorem RateSignature.dispersion (p:RateSignature π τ M r)
    (q:Result g₀ complete M) : Dispersion π τ M r := by
  obtain ⟨m,y,k⟩:=physicalSlope q p.positive
  refine ⟨p,p.secondIntegrable y,(p.variance y).1,fun _ e=>(p.variance e).2,?_⟩
  intro h
  obtain ⟨i,j⟩:=k h
  rw [(p.variance y).2]
  exact ⟨by grind,fun b₀=>by rw [j b₀];simp⟩

theorem Protocol.dispersion (u₀:Protocol l 𝒯 𝒰 𝒦 M π Z τ μ D)
    (p:∀r:ℝ,0≤r → TreeLaw l r W (𝒯 r) (𝒰 r) (𝒦 r))
    (k:∀r:ℝ,0≤r → (𝒰 r).back 0=M r) (nw:Network c b d e W)
    (q:Result g₀ complete M) :
    Dispersion π τ M 0 ∧ ∀r:ℝ,0<r → Dispersion μ (replayTime τ (atRate D r)) M r := by
  have v:=u₀.signature p k nw
  exact ⟨v.1.dispersion q,fun r h=>(v.2 r h).dispersion q⟩

#print axioms Protocol.dispersion

end RealRestart.Transition

