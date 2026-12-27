import SemigroupCadlagReal
import SemigroupStable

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

theorem TreeLaw.stable (p:TreeLaw l r W T U κ) :
    Stable (action l (absorb T)) (target l) := by
  refine ⟨p.kernels.toFamily,?_⟩
  intro f h L ε i b₀
  have q:=p.dynamics.feller
  obtain ⟨δ,v,z⟩:=q.continuous _ (sampleCont l h) L ε i b₀
  refine ⟨δ,v,?_⟩
  intro s t j a k y w x
  obtain ⟨o,rfl⟩:=covered x
  rw [actionAt l q j h,actionAt l q k h]
  rw [abs_le] at w
  rcases le_total s t with m|m
  · exact abs_le.mpr (z s t j m y (by grind) o)
  rw [abs_sub_comm]
  exact abs_le.mpr (z t s k m a (by grind) o)

/-- Survival read directly from the transition law of the absorbing process. -/
def outsideMass (κ:ℝ→Kernel (Space c b d e) (Space c b d e)) (l:Lengths c b d e)
    (s:ℝ) (x:Space c b d e):=(κ s x).real ({target l}ᶜ)

theorem TreeLaw.massAt (p:TreeLaw l r W T U κ) (x:Space c b d e) :
    ContinuousOn (fun t=>outsideMass κ l t x) (Set.Ici 0) := by
  obtain ⟨o,rfl⟩:=covered x
  have k:ContinuousOn (life T o) (Set.Ici 0):=by
    intro t i
    apply Metric.continuousWithinAt_iff.mpr
    intro ε b₀
    have n:0≤t:=i
    obtain ⟨δ,j,v⟩:=((p.dynamics.survival o).2 (t+1)) t ⟨n,by grind⟩ (ε/2) (half_pos b₀)
    refine ⟨min δ 1,lt_min j zero_lt_one,?_⟩
    intro y a h
    rw [Real.dist_eq,lt_min_iff,abs_lt,abs_lt] at h
    have :=v y ⟨a,by grind⟩ (by grind) (by grind)
    rw [Real.dist_eq,abs_lt]
    grind
  exact k.congr (fun _ i=>p.survival _ _ i)

theorem TreeLaw.killedAction (p:TreeLaw l r W T U κ) (h:Continuous f) (z:f (target l)=0)
    (i:0≤t) (o:Spot c b d e) :
    action l (absorb T) t f (embed o)=o.get (T t (sample l f)) := by
  have j:=sampleVanish l h z
  rw [actionAt l p.dynamics.feller i h,absorb,j.sameCenter,j.tip,o.mixAt,zero_mul,add_zero]

theorem TreeLaw.seesGenerator (p:TreeLaw l r W T U κ) (h:Continuous f) (j:Continuous g)
    (z:f (target l)=0) (y:g (target l)=0) (a:InitialDerivative (action l (absorb T)) f g) :
    Acts c b d e r W (sample l f) (sample l g) := by
  apply (p.dynamics.killed.generator _ _ (sampleVanish l h z) (sampleVanish l j y)).mp
  intro ε i
  obtain ⟨δ,k,v⟩:=a _ i
  refine ⟨δ,k,?_⟩
  intro t n s o
  rw [o.mixAt,sampleGet,sampleGet,←p.killedAction h z n.le]
  exact v _ n s _

theorem TreeLaw.solveDerivative (p:TreeLaw l r W T U κ) (h:Continuous f) (z:f (target l)=0) :
    ∃H:Space c b d e→ℝ,Continuous H ∧ H (target l)=0 ∧
      InitialDerivative (action l (absorb T)) H (fun x=>-f x) := by
  have k:=sampleVanish l h z
  obtain ⟨H,u,v,_⟩:=p.dynamics.inverse _ k.graph
  have e:graphValue (sample l f)=f:=by
    funext x
    obtain ⟨o,rfl⟩:=covered x
    rw [graphValueAt l k.graph,sampleGet]
  have j:=p.potentialDerivative u v k
  rw [e] at j
  exact ⟨_,graphContinuous l v.graph,(graphValueAt l v.graph (.trunk 0 ⟨le_rfl,l.cp.le⟩)).trans
    v.tip,j⟩

#print axioms TreeLaw.seesGenerator
#print axioms TreeLaw.solveDerivative

end RealRestart.Transition

