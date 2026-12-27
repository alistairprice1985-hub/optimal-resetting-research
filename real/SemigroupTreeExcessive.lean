import SemigroupProcessReal
import SemigroupTranslated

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

theorem actionInitial (l:Lengths c b d e) (p:Feller c b d e r W A)
    (h:Continuous f) (x:Space c b d e) :
    Tendsto (fun t=>action l A t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨o,rfl⟩:=covered x
  apply Metric.tendsto_nhds.mpr
  intro ε i
  have v:=sampleCont l h
  obtain ⟨δ,y,w⟩:=p.continuous _ v 1 _ zero_le_one (half_pos i)
  filter_upwards [Ioo_mem_nhdsGT (lt_min y zero_lt_one)] with t a
  have j:0<t:=a.1
  obtain ⟨b,g⟩:=lt_min_iff.mp a.2
  have e:=w 0 t le_rfl j.le g.le (by grind) o
  rw [p.identity _ v o,sampleGet] at e
  rw [actionAt l p j.le h,Real.dist_eq,abs_lt]
  grind

theorem actionKilled (l:Lengths c b d e) (p:Feller c b d e r W (absorb T))
    (i:0≤t) (h:C₀ c b d e H) (o:Spot c b d e) :
    action l (absorb T) t (graphValue H) (embed o)=o.get (T t H) := by
  rw [actionRead l p i h.graph,absorb,h.sameCenter,h.tip,o.mixAt,zero_mul,add_zero]

theorem TreeLaw.potentialExcessive (p:TreeLaw l r W T U κ) (nw:Network c b d e W)
    (rr:0≤r) (q:Potential c b d e r W H V) (v:CGraph c b d e V) (e:Each c b d e V) :
    Excessive (action l (absorb T)) (graphValue H) := by
  have h:=q.continuous complete nw
  have d:=p.dynamics
  refine ⟨graphContinuous l h.graph,?_,?_⟩
  · intro x
    obtain ⟨o,rfl⟩:=covered x
    rw [graphValueAt l h.graph]
    exact posAt (d.killed.potentialPositive complete nw rr l.cp d.spatial q v e) o
  intro t i x
  obtain ⟨o,rfl⟩:=covered x
  rw [actionKilled l d.feller i h,graphValueAt l h.graph]
  rcases i.eq_or_lt with g|g
  · rw [←g,d.killed.identity _ h o]
  have y:=d.killed.occupationAt complete nw rr l.cp q v o i
  have z:=y.1 _ (Short.Vol.Lower.step (t:=0) .start i
    (fun t _ _=>d.killed.positiveAt (v.reg complete nw) e o t))
  rw [pointPos _ _ _ g] at z
  grind

theorem oppositeZero (v:C₀ c b d e V) : C₀ c b d e (opposite V) := by
  have d:CGraph c b d e (opposite V):=v.graph.affine v.graph _
  obtain ⟨i,j,k,h,g,w,z⟩:=graphIff.mp d
  refine ⟨i,j,k,h,?_,⟨g,w⟩,z⟩
  dsimp only [opposite,mix,pair]
  rw [v.tip]
  grind

theorem TreeLaw.potentialDerivative (p:TreeLaw l r W T U κ)
    (q:Potential c b d e r W H V) (h:C₀ c b d e H) (v:C₀ c b d e V) :
    InitialDerivative (action l (absorb T)) (graphValue H) (fun x=>-graphValue V x) := by
  intro ε i
  obtain ⟨δ,y,w⟩:=(p.dynamics.killed.generator _ _ h (oppositeZero v)).mpr (q.negative complete) ε i
  refine ⟨δ,y,?_⟩
  intro t k m x
  obtain ⟨o,rfl⟩:=covered x
  simp only [actionKilled l p.dynamics.feller k.le h,graphValueAt l h.graph,graphValueAt l v.graph]
  have z:=w _ k m o
  rw [o.mixAt,o.oppositeAt] at z
  exact z

#print axioms TreeLaw.potentialExcessive
#print axioms TreeLaw.potentialDerivative

end RealRestart.Transition

