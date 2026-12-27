import SemigroupFlatGraph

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

theorem Feller.unique (p:Feller c b d e r W S₁) (q:Feller c b d e r W S₂)
    (hc:CompleteUnit R) (nw:Network c b d e W) (rr:0≤r)
    (m:Potential c b d e r W H (unit R)) (i:0≤t) (v:CGraph c b d e V) :
    Same c b d e (S₁ t V) (S₂ t V) := by
  have j:C₀ c b d e (center V):=v
  obtain ⟨U,k⟩:=m.solve hc nw rr ((j.strong hc nw.lengths).reg hc)
  have a:=(Acts.strong k).c₀ hc nw.lengths
  have b₀ : GenAtZero c b d e S₂ (opposite U) (center V) := by
    apply (q.generator _ _ a.graph j.graph).mpr
    rw [a.sameCenter]
    exact ⟨j,k⟩
  intro o
  have y:=p.agreeImage q hc a.graph j.graph b₀ i o
  have u:=unitGraph hc c b d e
  rw [←rebuild V,p.linear _ i _ _ j.graph u _ o,q.linear _ i _ _ j.graph u _ o,
    o.mixAt,o.mixAt,y,p.unital _ i o,q.unital _ i o]

theorem noTarget (S₁:R → Arbor.Tree R → Arbor.Tree R) (t:R)
    (i:C₀ c b d e U) : Same c b d e (absorb S₁ t U) (S₁ t U) := by
  intro o
  rw [absorb,i.sameCenter,i.tip,o.mixAt];grind

namespace Killed
variable (p:Killed c b d e r W S₁)
include p
theorem lifeSup (hc:CompleteUnit R) (cp:0<c) (o:Spot c b d e) (i:0≤t) (z:R) :
    life S₁ o t≤z ↔ ∀ U,C₀ c b d e U → Each c b d e U → BelowG c b d e U (unit R) →
      o.get (absorb S₁ t U)≤z := by
  by_cases j:0<t
  · rw [p.lifePositiveTime o j,p.mass t j o z]
    constructor
    · intro h U u v w
      rw [noTarget _ _ u o];exact h U u v w
    intro h U u v w
    rw [←noTarget S₁ t u o];exact h U u v w
  rw [show t=0 by grind,life]
  split
  next a =>
    rw [pointZero,o.oneGet]
    constructor
    · intro h U u _ w
      rw [p.initialGraph u.graph o]
      have :=w o
      rw [o.oneGet] at this;exact le_trans this h
    intro h
    obtain ⟨U,u,v,w,y⟩:=Spot.ramp hc cp a
    rw [←y,←p.initialGraph u.graph o]
    exact h U u v w
  next a =>
    constructor
    · intro h U u _ _
      rw [p.initialGraph u.graph o,Spot.dead a u];exact h
    intro h
    have z₀:=unitGraph hc c b d e
    have q:C₀ c b d e (center (unit R)):=z₀
    have y (l:Spot c b d e):l.get (center (unit R))=0:=by
      rw [l.centerAt,l.oneGet,show (unit R).trunk 0=1 by rfl];grind
    rw [←y o,←p.initialGraph q.graph o]
    exact h _ q (posOf (fun l=>by rw [y];exact le_refl _))
      (fun l=>by rw [y,l.oneGet];exact zero_le_one)

theorem lifeGeometric (hc:CompleteUnit R) (nw:Network c b d e W) (rr:0≤r) (cp:0<c)
    (q:Potential c b d e r W U (unit R)) (bd:Size c b d e B U) (i:0<B)
    (o:Spot c b d e) (n:Nat) (a:(n:R)*(2*B)≤t) :
    (2:R)^n*life S₁ o t≤1 := by
  unfold life
  split
  next =>exact p.geometric hc nw rr cp q bd i o n a
  next =>rw [Semiring.mul_zero];exact zero_le_one
end Killed
#print axioms Feller.unique
#print axioms Killed.lifeSup

end Stopped

