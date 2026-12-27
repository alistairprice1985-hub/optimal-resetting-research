import SemigroupRemoveReset
import SemigroupRenewal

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

theorem TreeLaw.pair (p:TreeLaw l 0 W T U κ) (p₁:TreeLaw l r W A V κ₀)
    (nw:Network c b d e W) (rr:0≤r) :
    RestartPair (action l (absorb T)) (action l (absorb A)) (outsideMass κ l) r
      (target l) (start l) := by
  refine ⟨p.stable,p₁.stable,rr,p.massAt,?_,fun _ h z=>p₁.solveDerivative h z,
    fun _ _ k j z y u x s i=>p.removeDerivative p₁ nw k j z y u x i⟩
  intro s i x
  obtain ⟨o,rfl⟩:=covered x
  rw [outsideMass,p.survival _ _ i]
  exact (p.dynamics.survival o).1.range _ i

/-- The restart decomposition of every transition law on the absorbing tree. -/
theorem TreeLaw.resetFormula (p:TreeLaw l 0 W T U κ) (p₁:TreeLaw l r W A V κ₀)
    (nw:Network c b d e W) (rr:0≤r) (h:Continuous f) (i:0≤t) (x:Space c b d e) :
    (∫ y,f y ∂κ₀ t x)=f (target l)+Real.exp (-r*t)*((∫ y,f y ∂κ t x)-f (target l))+
      ∫ s in (0:ℝ)..t,Real.exp (-r*s)*r*(κ s x).real ({target l}ᶜ)*
        ((∫ y,f y ∂κ₀ (t-s) (start l))-f (target l)) := by
  rw [(p₁.kernels.measures _ i).integral _ _ h,(p.kernels.measures _ i).integral _ _ h,
    (p.pair p₁ nw rr).resetFormula h i x]
  congr 1
  apply intervalIntegral.integral_congr
  intro s m
  rw [Set.uIcc_of_le i] at m
  dsimp only [resetDensity,outsideMass]
  rw [(p₁.kernels.measures _ (sub_nonneg.mpr m.2)).integral _ _ h]

#print axioms TreeLaw.pair
#print axioms TreeLaw.resetFormula

end RealRestart.Transition

