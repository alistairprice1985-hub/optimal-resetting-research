import SemigroupSample

noncomputable section
namespace RealRestart.Transition
open Stopped
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b c d e r t s K x y L ε : ℝ} {U V W : Arbor.Tree ℝ}
variable {T A B : ℝ → Arbor.Tree ℝ → Arbor.Tree ℝ}

open Short.Vol

/-- Extend along each segment using the nearest endpoint elsewhere. -/
def graphValue (U:Arbor.Tree ℝ) (z:Space c b d e) :=
  U.trunk (clip c z.val.1) + (U.bridge (clip b (z.val.1-c))-U.bridge 0) +
  (U.back (clip d (z.val.1-(c+b)))-U.back 0) + (U.side (clip e z.val.2)-U.side 0)

theorem graphValueAt (l:Lengths c b d e) (h:CGraph c b d e U) (o:Spot c b d e) :
    graphValue U (embed o)=o.get U := by
  obtain ⟨_,_,_,_,f₀,f₁,j⟩:=graphIff.mp h
  have b₀:=l.b₀
  cases o with
  | trunk x p =>
    dsimp only [graphValue,embed,coords,Spot.get]
    rw [clipEq p,clipBelow l.b₀ (by have:=p.2;grind),clipBelow l.d₀ (by have:=p.2;grind),
      clipBelow l.e₀ le_rfl];grind
  | bridge x p =>
    dsimp only [graphValue,embed,coords,Spot.get]
    rw [clipAbove (show c≤c+x by have:=p.1;grind),show c+x-c=x by grind,clipEq p,
      clipBelow l.d₀ (by have:=p.2;grind),clipBelow l.e₀ le_rfl];grind
  | back x p =>
    dsimp only [graphValue,embed,coords,Spot.get]
    rw [clipAbove (show c≤c+b+x by have:=p.1;grind),
      clipAbove (show b≤c+b+x-c by have:=p.1;grind),
      show c+b+x-(c+b)=x by grind,clipEq p,clipBelow l.e₀ le_rfl];grind
  | side x p =>
    dsimp only [graphValue,embed,coords,Spot.get]
    rw [clipAbove (show c≤c from le_rfl),clipBelow l.b₀ (by grind),
      clipBelow l.d₀ (by grind),clipEq p];grind

theorem clipped {X:Type} [TopologicalSpace X] {g:X→ℝ} {f:ℝ→ℝ}
    (p:EdgeC L f) (z:0≤L) (w:Continuous g) :
    Continuous fun x=>f (clip L (g x)) :=
  (edgeIff.mp p).comp_continuous ((clipContinuous L).comp w) (fun _=>clipInside z _)

theorem graphContinuous (l:Lengths c b d e) (h:CGraph c b d e U) :
    Continuous (graphValue (c:=c) (b:=b) (d:=d) (e:=e) U) := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩:=graphIff.mp h
  have x:Continuous (fun z:Space c b d e=>z.val.1):=continuous_subtype_val.fst
  have y:Continuous (fun z:Space c b d e=>z.val.2):=continuous_subtype_val.snd
  exact (((clipped h₀ l.cp.le x).add
    ((clipped h₁ l.b₀ (x.sub continuous_const)).sub continuous_const)).add
    ((clipped h₂ l.d₀ (x.sub continuous_const)).sub continuous_const)).add
    ((clipped h₃ l.e₀ y).sub continuous_const)

theorem sampleRoundTrip (l:Lengths c b d e) (h:CGraph c b d e U) :
    Same c b d e (sample l (graphValue U)) U := by
  intro o
  rw [sampleGet,graphValueAt l h]

theorem readRoundTrip (l:Lengths c b d e) {f:Space c b d e → ℝ} (h:Continuous f) :
    graphValue (sample l f)=f := by
  funext x
  obtain ⟨o,rfl⟩:=covered x
  rw [graphValueAt l (sampleCont l h),sampleGet]

#print axioms readRoundTrip

end RealRestart.Transition

