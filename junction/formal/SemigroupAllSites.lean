import SemigroupTrace

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R} {o:Spot c b d e}

/-- A continuous observable on the graph, without the vanishing target condition. -/
def CGraph (c b d e:R) (V:Arbor.Tree R) := C₀ c b d e (center V)

theorem rebuild (V:Arbor.Tree R) : mix (V.trunk 0) (center V) (unit R)=V := by
  cases V
  unfold center mix unit
  congr 1 <;>funext x <;>unfold pair <;>grind

theorem CGraph.reg (v:CGraph c b d e V) (hc:CompleteUnit R) (nw:Network c b d e W) :
    RegTree c b d e V := by
  rw [←rebuild V]
  exact regMix _ ((C₀.strong v hc nw.lengths).reg hc) (unitReg _ _ _ _)

theorem C₀.graph (v:C₀ c b d e V) : CGraph c b d e V := by
  have z : center V=V := by
    unfold center;rw [v.tip];cases V
    unfold mix
    congr 1 <;>funext x <;>unfold pair <;>grind
  unfold CGraph;rw [z];exact v

theorem unitGraph (hc:CompleteUnit R) (c b d e:R) : CGraph c b d e (unit R) := by
  have z : center (unit R)=⟨fun _=>0,fun _=>0,fun _=>0,fun _=>0⟩ := by
    unfold center mix unit
    congr 1 <;>funext x <;>unfold pair <;>grind
  unfold CGraph;rw [z]
  exact ⟨prCont hc (Pr.const hc 0),prCont hc (Pr.const hc 0),prCont hc (Pr.const hc 0),
    prCont hc (Pr.const hc 0),rfl,⟨rfl,rfl⟩,rfl⟩

theorem Frame.killed (D₀ : Frame c b d e r W) (N:Ultra R) (cp:0<c) :
    Killed c b d e r W (D₀.flow N) :=
  ⟨D₀.semigroup N,fun _ j => (D₀.unitStrong N cp j).c₀ D₀.comp D₀.net.lengths,
   fun _ _ j k => D₀.unitCompose N cp j k,D₀.mass N cp⟩

namespace Killed
variable (p:Killed c b d e r W S₁) (hc:CompleteUnit R) (nw:Network c b d e W) (rr:0≤r)
include p hc nw rr
theorem uniquePoint (q:Killed c b d e r W S₂) (o:Spot c b d e) (v:CGraph c b d e V) :
    point S₁ o V=point S₂ o V := by
  funext t
  unfold point
  split
  next i =>
    have l:=le_of_lt i
    have a:=(C₀.strong v hc nw.lengths).reg hc
    have b₀:=unitReg c b d e
    have y:=Semigroup.unique p.toSemigroup q.toSemigroup hc nw rr v l o
    rw [←rebuild V,p.linear t l _ _ a b₀ _ o,q.linear t l _ _ a b₀ _ o,o.mixAt,o.mixAt,
      y,p.uniqueMass q hc nw rr i o]
  next => rfl

theorem live (cp:0<c) (o:Spot c b d e) : Decay (point S₁ o (unit R)) := by
  obtain ⟨D₁⟩ := frame hc nw rr
  obtain ⟨N₀⟩ := free (R:=R)
  rw [p.uniquePoint hc nw rr (D₁.killed N₀ cp) o (unitGraph hc _ _ _ _)]
  exact D₁.liveAt N₀ o

theorem dynkinAt (cp:0<c) (o:Spot c b d e) (a:Acts c b d e r W U V) (v:CGraph c b d e V)
    (j:0≤t) : Integral (point S₁ o V) t (point S₁ o U t-o.get U) := by
  obtain ⟨D₁⟩ := frame hc nw rr
  obtain ⟨N₀⟩ := free (R:=R)
  have i:=D₁.killed N₀ cp
  rw [p.uniquePoint hc nw rr i o v,p.uniquePoint hc nw rr i o (a.strong.c₀ hc nw.lengths).graph]
  exact D₁.dynkinAt N₀ o a (v.reg hc nw) v j
end Killed

#print axioms Killed.dynkinAt

end Stopped

