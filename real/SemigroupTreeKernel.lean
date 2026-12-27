import SemigroupKernels
import SemigroupAction
import SemigroupOpenMass

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open MeasureTheory ProbabilityTheory
variable {κ:ℝ → Kernel (Space c b d e) (Space c b d e)}

theorem onTree (l:Lengths c b d e) (p:Feller c b d e r W A) :
    Family (action l A) (target l) := by
  refine ⟨fun _ i=>actionOperator l p i,?_,?_,
    fun _ _ j i _ h=>actionCompose l p j i h⟩
  · intro f h
    funext x
    obtain ⟨o,rfl⟩:=covered x
    rw [actionAt l p le_rfl h,p.identity _ (sampleCont l h) o,sampleGet]
  intro t i f h
  let o:Spot c b d e:=.trunk 0 ⟨le_rfl,l.cp.le⟩
  change action l A t f (embed o)=f (embed o)
  rw [actionAt l p i h,←sampleGet l f o]
  exact p.fixed t i _ (sampleCont l h)

theorem sampleVanish (l:Lengths c b d e) {f:Space c b d e→ℝ}
    (h:Continuous f) (z:f (target l)=0) : C₀ c b d e (sample l f) := by
  obtain ⟨a,b₀,y,u,i,j,k⟩:=graphIff.mp (sampleCont l h)
  refine ⟨a,b₀,y,u,?_,⟨i,j⟩,k⟩
  exact (sampleGet l f (.trunk 0 ⟨le_rfl,l.cp.le⟩)).trans z

theorem kernelLife (l:Lengths c b d e) (p:Dynamics c b d e r W T U)
    (h:Kernels (action l (absorb T)) κ (target l)) (o:Spot c b d e) (i:0≤t) :
    (κ t (embed o)).real ({target l}ᶜ)=life T o t := by
  have v:=h.measures _ i
  letI:=v.toIsMarkovKernel
  apply le_antisymm
  · apply (outside _ _ _).mpr
    intro f w z a y
    rw [v.integral _ _ w,actionAt l p.feller i w]
    apply (p.mass o t i _).mp le_rfl _ (sampleVanish l w z)
    · apply posOf
      intro u;rw [sampleGet];exact a _
    intro u;rw [sampleGet,u.oneGet];exact y _
  apply (p.mass o t i _).mpr
  intro V w z y
  have q:=graphContinuous l w.graph
  have a : graphValue V (target l)=0 :=
    (graphValueAt l w.graph (.trunk 0 ⟨le_rfl,l.cp.le⟩)).trans w.tip
  rw [←actionRead l p.feller i w.graph o,←v.integral _ _ q]
  apply (outside _ _ _).mp le_rfl _ q a
  · intro x
    obtain ⟨u,rfl⟩:=covered x
    rw [graphValueAt l w.graph]
    exact posAt z u
  intro x
  obtain ⟨u,rfl⟩:=covered x
  rw [graphValueAt l w.graph,←u.oneGet]
  exact y u

/-- An absorbing Feller transition law, including its survival probabilities
    and mean occupation at every initial point. -/
structure TreeLaw (l:Lengths c b d e) (r:ℝ) (W:Arbor.Tree ℝ)
    (T:ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ) (U:Arbor.Tree ℝ)
    (κ:ℝ → Kernel (Space c b d e) (Space c b d e)) : Prop where
  dynamics : Dynamics c b d e r W T U
  kernels : Kernels (action l (absorb T)) κ (target l)
  survival : ∀ o:Spot c b d e,∀ t:ℝ,0≤t →
    (κ t (embed o)).real ({target l}ᶜ)=life T o t

theorem realization (l:Lengths c b d e) (p:Dynamics c b d e r W T U) :
    ∃ κ,TreeLaw l r W T U κ := by
  obtain ⟨k,v⟩:=(onTree l p.feller).construct
  exact ⟨k,p,v,fun o _ i=>kernelLife l p v o i⟩

#print axioms realization

end RealRestart.Transition

