import SemigroupCommonReal

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

/-- All rates use the same independent stream of no-reset paths and
exponential thresholds. At zero the clock is ignored. -/
abbrev Trials (c b d e:ℝ) := Transition.Stream (Records (Space c b d e))

def trials (π:Observations c b d e) : Measure (Trials c b d e):=
  streams (π:Measure (Records (Space c b d e)))

instance trialsProb (π:Observations c b d e) : IsProbabilityMeasure (trials π):=
  streamsProbability (π:Measure (Records (Space c b d e)))

def run (g:Medium w v z b c d e K)
    (Z:ℝ→Records (Space c b d e)→Space c b d e) (r:ℝ) :=
  coupled Z (delay (target (lengths g)) (start (lengths g))) takeTrial r

/-- The objective defined solely by integration over random paths. Its
values on negative inputs will never be used. -/
def reported (g:Medium w v z b c d e K)
    (π:Observations c b d e) (Z:ℝ→Records (Space c b d e)→Space c b d e) (r:ℝ) :=
  ∫ ω, firstVisit (run g Z r) (target (lengths g)) ω ∂(trials π)

/-- The experiment is required to have the specified diffusion dynamics.
No equality of its mean with the transfer formula is a hypothesis. -/
def Runs (g:Medium w v z b c d e K)
    (π:Observations c b d e) (Z:ℝ→Records (Space c b d e)→Space c b d e) : Prop :=
  ∃ (T:ℝ→ℝ→Arbor.Tree ℝ→Arbor.Tree ℝ) (U:ℝ→Arbor.Tree ℝ)
    (κ:ℝ→ℝ→Kernel (Space c b d e) (Space c b d e)) (M:ℝ→ℝ),
     (∀r:ℝ, 0≤r → TreeLaw (lengths g) r (oriented b c w v z) (T r) (U r) (κ r)) ∧
     Experiment (lengths g) T U κ M (π:Measure _) Z
       (delay (target (lengths g)) (start (lengths g))) (trials π) takeTrial

theorem existsRuns (g:Medium w v z b c d e K) : ∃π Z,Runs g π Z:=by
  obtain ⟨_,T,U,κ,π,Z,h,p⟩:=independentResets g
  exact ⟨π,Z,T,U,κ,_,fun r i=>(h r i).1,p⟩

variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {Y:ℝ→Ω→Space c b d e} {τ:Ω→ℝ}
variable {T:ℝ→Arbor.Tree ℝ→Arbor.Tree ℝ} {U:Arbor.Tree ℝ}
variable {κ:ℝ→Kernel (Space c b d e) (Space c b d e)}

/-- Transfer the mean even if only the target visit set and
one-time marginals of an alternative realization are known. -/
theorem identify (i:0≤r)
    (p:TreeLaw (lengths g) r (oriented b c w v z) T U κ)
    (a:Absorbed μ Y τ κ (target (lengths g)) (start (lengths g))) :
    Integrable (firstVisit Y (target (lengths g))) μ ∧
    (∫ ω,firstVisit Y (target (lengths g)) ω ∂μ)=physicalMean g complete r:=by
  obtain ⟨_,S,V,η,t⟩:=kernelFamily g
  obtain ⟨j,u,_⟩:=t r i
  let o:Spot c b d e:=.back 0 ⟨le_rfl,(lengths g).d₀⟩
  have law (s:ℝ) (k:0≤s) : (κ s (start (lengths g))).real ({target (lengths g)}ᶜ)=
      life (S r) o s:=by
    rw [p.unique j k]
    exact j.survival o s k
  have y:=a.mean law (j.dynamics.survival o).1 ((j.dynamics.total o _).mpr rfl)
  exact ⟨y.1,y.2.trans u⟩

theorem Runs.eq {π:Observations c b d e} {Z:ℝ→Records (Space c b d e)→Space c b d e}
    (a:Runs g π Z): EqOn (reported g π Z) (physicalMean g complete) (Ici 0):=by
  obtain ⟨T,U,κ,M,h,p⟩:=a
  intro r i
  exact (identify i (h r i) (p.path r i).toAbsorbed).2

#print axioms existsRuns
#print axioms identify
#print axioms Runs.eq

end RealRestart.Launch
