import SemigroupRegenerationReal
import SemigroupFullReplay
import SemigroupRateCoupling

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

theorem TreeLaw.startData (p:TreeLaw l r W A V κ₀) :
    (∀t:ℝ,0≤t → (κ₀ t (start l)).real ({target l}ᶜ)=tail A t) ∧
    Decay (tail A) ∧ Lifetime (tail A) (V.back 0) := by
  let o:Spot c b d e:=.back 0 ⟨le_rfl,l.d₀⟩
  have y:life A o=tail A:=by
    funext t
    rw [life,if_pos (show o.active from trivial)]
    rfl
  rw [←y]
  exact ⟨p.survival o,(p.dynamics.survival o).1,(p.dynamics.total o _).mpr rfl⟩

theorem TreeLaw.replayAtStart (p:TreeLaw l 0 W T U κ) (p₁:TreeLaw l r W A V κ₀)
    (nw:Network c b d e W) (rr:0<r)
    (g:RegularProcess π Z τ (action l (absorb T)) κ (target l) (start l) (tail T) (U.back 0))
    (j:IndependentAttempts 1 π μ D) :
    FullReplay r π Z τ μ (atRate D r) (action l (absorb A)) κ₀
      (target l) (start l) (tail A) (V.back 0) := by
  obtain ⟨ν,Y,h⟩:=p₁.regularStart nw rr.le
  have b:Splicing π (ν:Measure _) Z Y τ (delay (target l) (start l))
      (action l (absorb T)) (action l (absorb A)) (outsideMass κ l) κ κ₀
      (target l) (start l) (start l) (tail T) (tail A) (U.back 0) (V.back 0) r:=
    ⟨g,h,p.kernels,p₁.kernels,p.pair p₁ nw rr.le,fun _ _ _=>rfl,rr⟩
  obtain ⟨v,w,y⟩:=p₁.startData
  exact b.fullReplay (j.scaled rr) v w y (p₁.localDiffusion nw rr.le)

theorem TreeLaw.fromSite {Y:ℝ→E→Space c b d e} {σ:E→ℝ}
    (p:TreeLaw l 0 W T U κ) (p₁:TreeLaw l r W A V κ₀)
    (nw:Network c b d e W) (rr:0<r) (o:Spot c b d e)
    (g:RegularProcess π Z τ (action l (absorb T)) κ (target l) (embed o) (life T o) (o.get U))
    (h:RegularProcess μ Y σ (action l (absorb A)) κ₀ (target l) (start l) (tail A) (V.back 0)) :
    Diffusion (trial r π μ) (splice Z Y τ) (spliceTime τ σ) (action l (absorb A)) κ₀
      (target l) (embed o) (life A o) (o.get V) r (start l) ∧
      r*o.get V=(1+r*V.back 0)*(1-hittingTransform π τ r) := by
  have b:Splicing π μ Z Y τ σ (action l (absorb T)) (action l (absorb A))
      (outsideMass κ l) κ κ₀ (target l) (embed o) (start l) (life T o) (tail A)
      (o.get U) (V.back 0) r:=
    ⟨g,h,p.kernels,p₁.kernels,p.pair p₁ nw rr.le,fun _ _ _=>rfl,rr⟩
  have s:=(p₁.dynamics.survival o).1
  have m:=(p₁.dynamics.total o _).mpr rfl
  exact ⟨b.realization (p₁.survival o) s m (p₁.localDiffusion nw rr.le),
    b.transform (p₁.survival o) s m⟩

#print axioms TreeLaw.replayAtStart
#print axioms TreeLaw.fromSite

end RealRestart.Transition

