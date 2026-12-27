import SemigroupAllSites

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

def opposite (U:Arbor.Tree R) := mix (-2) U U

theorem Spot.oppositeAt (o:Spot c b d e) (U:Arbor.Tree R) :
    o.get (opposite U)= -o.get U := by rw [opposite,o.mixAt];grind

theorem oppositeTwice (U:Arbor.Tree R) : opposite (opposite U)=U := by
  cases U;unfold opposite mix
  congr 1 <;>funext x <;>unfold pair <;>grind

/-- Positive orientation of the Poisson problem. A solution U to -L U = V
    has zero boundary value even when the reward V does not. -/
def Potential (c b d e r:R) (W U V:Arbor.Tree R) :=
  Acts c b d e r W (opposite U) V

theorem Acts.affine (a:Acts c b d e r W U V) (f:Acts c b d e r W H J)
    (hc:CompleteUnit R) (z:R) : Acts c b d e r W (mix z U H) (mix z V J) := by
  intro s
  obtain ⟨A,p⟩:=a s
  obtain ⟨T,q⟩:=f s
  have eq : mix (-1) (feed s r (mix z U H)) (mix z V J)=
      mix z (mix (-1) (feed s r U) V) (mix (-1) (feed s r H) J) := by
    rw [feedMix]
    unfold mix;congr 1 <;>funext x <;>unfold pair <;>grind
  rw [eq];exact ⟨_,combine p q hc z⟩

namespace Potential
theorem negative (p:Potential c b d e r W U V) (hc:CompleteUnit R) :
    Acts c b d e r W U (opposite V) := by
  unfold Potential at p
  have g : Acts c b d e r W (opposite (opposite U)) (opposite V) := p.affine p hc (-2)
  rw [oppositeTwice] at g
  exact g

theorem continuous (p:Potential c b d e r W U V) (hc:CompleteUnit R)
    (nw:Network c b d e W) : C₀ c b d e U :=
  (p.negative hc).strong.c₀ hc nw.lengths

theorem affine (a:Potential c b d e r W U V) (f:Potential c b d e r W H J)
    (hc:CompleteUnit R) (z:R) : Potential c b d e r W (mix z U H) (mix z V J) := by
  have g : opposite (mix z U H)=mix z (opposite U) (opposite H) := by
    unfold opposite mix;congr 1 <;>funext x <;>unfold pair <;>grind
  unfold Potential;rw [g];exact Acts.affine a f hc z

theorem bare (p : Equation c b d e r W V U H) (hc:CompleteUnit R) :
    Potential c b d e r W U (mix (-(r*U.back 0)) V (unit R)) := by
  intro s
  have a := raiseEq (combine p p hc (-2)) s
  have eq : mix (s-r) (opposite V) (opposite U) =
      mix (-1) (feed s r (opposite U)) (mix (-(r*U.back 0)) V (unit R)) := by
    unfold opposite mix feed unit
    congr 1 <;>funext x <;>unfold pair refuel <;>grind
  rw [←eq];exact ⟨_,a⟩

theorem rankOne (q:Potential c b d e r W U (unit R)) (hc:CompleteUnit R)
    (p:Equation c b d e r W V X₀ H) :
    Potential c b d e r W (mix (r*X₀.back 0) X₀ U) V := by
  have k : mix (r*X₀.back 0) (mix (-(r*X₀.back 0)) V (unit R)) (unit R)=V := by
    cases V;unfold mix;congr 1 <;>funext x <;>unfold pair <;>grind
  have a:=(bare p hc).affine q hc (r*X₀.back 0)
  rw [k] at a;exact a

theorem solve (q:Potential c b d e r W U (unit R)) (hc:CompleteUnit R)
    (nw:Network c b d e W) (rr:0≤r) (v:RegTree c b d e V) :
    ∃ X₀, Potential c b d e r W X₀ V := by
  obtain ⟨X,H,g⟩:=nw.solve hc rr v
  exact ⟨_,q.rankOne hc g⟩
end Potential

open Short.RI.Occ Prism.JunctionLink
variable {w₀ w₁ w₂:R → R}
theorem mediumPotential (hc:CompleteUnit R) (g:Medium w₀ w₁ w₂ b c d e K) (rr:0≤r) :
    ∃ U, Potential c b d e r (oriented b c w₀ w₁ w₂) U (unit R) ∧
      U.back 0=physicalMean g hc r := by
  obtain ⟨i,j,k⟩ := g.floor
  obtain ⟨a,l,t,m,n⟩ := g.lengths
  have w := graph i a l t j k m n
  obtain ⟨F,G,p,q,z⟩ := test (((canonical hc g).spatial r rr _).mpr rfl)
  refine ⟨opposite (center (readObs b c F)),?_,?_⟩
  · unfold Potential
    rw [oppositeTwice]
    exact fun s=>⟨_,wire hc w p s⟩
  have := p.values.1
  dsimp only [opposite,mix,pair,center,readObs,rev,unit]
  rw [show c-0=c by grind,z]
  grind
#print axioms mediumPotential
#print axioms Potential.solve

end Stopped

