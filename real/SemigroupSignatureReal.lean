import SemigroupSignature
import SemigroupRatePair
import SemigroupProtocol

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

theorem TreeLaw.bothTransforms {Y:ℝ→E→Space c b d e} {σ:E→ℝ}
    (p:TreeLaw l s W T U κ) (p₁:TreeLaw l (s+r) W A V κ₀)
    (nw:Network c b d e W) (i:0≤s) (rr:0<r)
    (g:RegularProcess π Z τ (action l (absorb T)) κ (target l) (start l) (tail T) (U.back 0))
    (h:RegularProcess μ Y σ (action l (absorb A)) κ₀ (target l) (start l) (tail A) (V.back 0)) :
    hittingTransform π τ r=(1+r*V.back 0)⁻¹ ∧ MomentRadius μ σ r (U.back 0) := by
  have b:Splicing π μ Z Y τ σ (action l (absorb T)) (action l (absorb A))
      (outsideMass κ l) κ κ₀ (target l) (start l) (start l) (tail T) (tail A)
      (U.back 0) (V.back 0) r:=
    ⟨g,h,p.kernels,p₁.kernels,p.increase p₁ nw i rr.le,fun _ _ _=>rfl,rr⟩
  obtain ⟨v,w,y⟩:=p₁.startData
  exact ⟨(b.launchTransform v w y).1,b.radius v w y⟩

theorem rateSignature (p:∀r:ℝ,0≤r → TreeLaw l r W (𝒯 r) (𝒰 r) (𝒦 r))
    (k:∀r:ℝ,0≤r → (𝒰 r).back 0=M r) (nw:Network c b d e W) (i:0≤s)
    (g:RegularProcess π Z τ (action l (absorb (𝒯 s))) (𝒦 s)
      (target l) (start l) (tail (𝒯 s)) (M s)) :
    RateSignature π τ M s := by
  have m:=g.integrable
  have a:=g.expectation
  rw [g.toAbsorbed.first] at m a
  rw [←k s i] at g
  refine ⟨i,?_,g.toAbsorbed.measurable,g.toAbsorbed.nonneg,m,a,?_,?_⟩
  · intro r v
    rw [←k r v]
    exact (p r v).startData.2.2.1 _ _ .start
  · intro r j
    have w:=add_nonneg i j.le
    rw [←k _ w]
    obtain ⟨ν,Y,y⟩:=(p _ w).regularStart nw w
    exact ((p s i).bothTransforms (p _ w) nw i j g y).1
  intro r j h
  have w:=sub_nonneg.mpr h
  rw [←k _ w]
  obtain ⟨ν,Y,y⟩:=(p _ w).regularStart nw w
  have p₁:TreeLaw l (s-r+r) W (𝒯 s) (𝒰 s) (𝒦 s):=by rw [sub_add_cancel];exact p s i
  exact ((p _ w).bothTransforms p₁ nw w j y g).2

theorem Protocol.signature (u₀:Protocol l 𝒯 𝒰 𝒦 M π Z τ μ D)
    (p:∀r:ℝ,0≤r → TreeLaw l r W (𝒯 r) (𝒰 r) (𝒦 r))
    (k:∀r:ℝ,0≤r → (𝒰 r).back 0=M r) (nw:Network c b d e W) :
    RateSignature π τ M 0 ∧ ∀r:ℝ,0<r → RateSignature μ (replayTime τ (atRate D r)) M r :=
  ⟨rateSignature p k nw le_rfl u₀.unreset.toRegularProcess,
    fun r i=>rateSignature p k nw i.le (u₀.reset _ i).law.toRegularProcess⟩

#print axioms TreeLaw.bothTransforms
#print axioms Protocol.signature

end RealRestart.Transition

