import SemigroupTreeStable
import SemigroupDarDerivative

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

def removeTerm (r:ℝ) (F G:Arbor.Tree ℝ) :=
  mix (-(r*F.back 0)) (mix r G F) (Arbor.unit ℝ)

theorem removeActs (p:Acts c b d e r W U V) :
    Acts c b d e 0 W U (removeTerm r U V) := by
  intro s
  have q:mix (-1) (feed s 0 U) (removeTerm r U V)=mix (-1) (feed s r U) V:=by
    unfold removeTerm mix feed Arbor.unit
    congr 1 <;>funext x <;>unfold refuel pair <;>grind
  rw [q]
  exact p s

theorem TreeLaw.removeAt (p:TreeLaw l 0 W T U κ) (nw:Network c b d e W)
    (h:Continuous f) (j:Continuous g) (z:f (target l)=0) (y:g (target l)=0)
    (o:Spot c b d e) (r:ℝ) (i:0<t) :
    point T o (removeTerm r (sample l f) (sample l g)) t=
      action l (absorb T) t g (embed o)+r*action l (absorb T) t f (embed o)-
      r*outsideMass κ l t (embed o)*f (start l) := by
  have k:=p.dynamics.killed
  have e₀:=(sampleCont l h).reg complete nw
  have f₀:=(sampleCont l j).reg complete nw
  have v:(sample l f).back 0=f (start l):=sampleGet l f (.back 0 ⟨le_rfl,l.d₀⟩)
  rw [pointPos _ _ _ i,removeTerm,
    k.linear _ i.le _ _ (regMix r f₀ e₀) (unitReg _ _ _ _) _ o,o.mixAt,
    k.linear _ i.le _ _ f₀ e₀ _ o,o.mixAt,v,
    p.killedAction h z i.le,p.killedAction j y i.le,
    outsideMass,p.survival _ _ i.le,k.lifePositiveTime _ i]
  grind

theorem TreeLaw.removeDerivative (p:TreeLaw l 0 W T U κ) (p₁:TreeLaw l r W A V κ₀)
    (nw:Network c b d e W) (h:Continuous f) (j:Continuous g)
    (z:f (target l)=0) (y:g (target l)=0) (m:InitialDerivative (action l (absorb A)) f g)
    (x:Space c b d e) (i:0<t) :
    HasDerivAt (fun u=>action l (absorb T) u f x)
      (action l (absorb T) t g x+r*action l (absorb T) t f x-
        r*outsideMass κ l t x*f (start l)) t := by
  obtain ⟨o,rfl⟩:=covered x
  rw [←p.removeAt nw h j z y o r i]
  apply darDerivative (c:=o.get (sample l f)) i
  · have e:=Ici_mem_nhds i
    have c:=((p.stable.orbit j (embed o)).continuousAt e).add
      ((show ContinuousAt (fun _:ℝ=>r) t from continuousAt_const).mul
        ((p.stable.orbit h (embed o)).continuousAt e))
    have k:ContinuousAt (fun u=>action l (absorb T) u g (embed o)+r*action l (absorb T) u f (embed o)
        -r*outsideMass κ l u (embed o)*f (start l)) t:=
      c.sub ((continuousAt_const.mul ((p.massAt (embed o)).continuousAt e)).mul continuousAt_const)
    apply k.congr
    filter_upwards [Ioi_mem_nhds i] with u b
    exact (p.removeAt nw h j z y o r b).symm
  intro s k
  have d₀:=(sampleCont l j).affine (sampleCont l h) r
  have u:=p.dynamics.killed.dynkinAt complete nw le_rfl l.cp o
    (removeActs (p₁.seesGenerator h j z y m)) (d₀.affine (unitGraph complete _ _ _ _) _) k.le
  rw [pointPos _ _ _ k,←p.killedAction h z k.le] at u
  exact u

#print axioms TreeLaw.removeDerivative

end RealRestart.Transition

