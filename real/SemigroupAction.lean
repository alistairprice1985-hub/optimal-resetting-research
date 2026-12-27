import SemigroupRead
import SemigroupRiesz

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

variable {f g:Space c b d e → ℝ}

def action (l:Lengths c b d e) (A:ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ)
    (t:ℝ) (f:Space c b d e → ℝ) : Space c b d e → ℝ :=
  graphValue (A t (sample l f))

theorem actionAt (l:Lengths c b d e) (p:Feller c b d e r W A) (i:0≤t)
    (h:Continuous f) (o:Spot c b d e) :
    action l A t f (embed o)=o.get (A t (sample l f)) :=
  graphValueAt l (p.preserves t i _ (sampleCont l h)) o

theorem actionOperator (l:Lengths c b d e) (p:Feller c b d e r W A) (i:0≤t) :
    Operator (action l A t) := by
  constructor
  · intro f h
    exact graphContinuous l (p.preserves _ i _ (sampleCont l h))
  · intro f h n x
    obtain ⟨o,rfl⟩:=covered x
    rw [actionAt l p i h]
    apply posAt _ o
    apply p.positive _ i _ (sampleCont l h)
    exact posOf (fun z=>by rw [sampleGet];exact n _)
  · intro f g h k a x
    obtain ⟨o,rfl⟩:=covered x
    rw [actionAt l p i (f:=fun z=>f z+a*g z) (h.add (continuous_const.mul k)),actionAt l p i h,actionAt l p i k]
    have y : sample l (fun y=>f y+a*g y) = mix a (sample l f) (sample l g) := rfl
    rw [y,p.linear _ i _ _ (sampleCont l h) (sampleCont l k) _ o,o.mixAt]
  intro x
  obtain ⟨o,rfl⟩:=covered x
  rw [actionAt l p i continuous_const,show sample l (fun _=>1)=Arbor.unit ℝ by rfl,p.unital _ i o,o.oneGet]

theorem actionRead (l:Lengths c b d e) (p:Feller c b d e r W A) (i:0≤t)
    (h:CGraph c b d e U) (o:Spot c b d e) :
    action l A t (graphValue U) (embed o)=o.get (A t U) := by
  have y:=graphContinuous l h
  rw [actionAt l p i y]
  have z := p.contract _ i _ _ (sampleCont l y) h 0
    (fun m=>by rw [sampleRoundTrip l h m];grind) o
  grind

theorem actionCompose (l:Lengths c b d e) (p:Feller c b d e r W A)
    (j:0≤s) (i:0≤t) (h:Continuous f) :
    action l A (s+t) f=action l A t (action l A s f) := by
  funext x
  obtain ⟨o,rfl⟩:=covered x
  rw [actionAt l p (add_nonneg j i) h,p.compose _ _ j i _ (sampleCont l h) o]
  exact (actionRead l p i (p.preserves _ j _ (sampleCont l h)) o).symm
#print axioms actionCompose

end RealRestart.Transition

