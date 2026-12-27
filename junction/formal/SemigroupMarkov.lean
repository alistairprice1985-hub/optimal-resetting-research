import SemigroupAbsorb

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

namespace Killed
variable (p:Killed c b d e r W S₁) (hc:CompleteUnit R) (nw:Network c b d e W)
include p hc nw

theorem linearGraph (i:0≤t) (a:CGraph c b d e U) (b₀:CGraph c b d e V) (x:R) :
    Same c b d e (absorb S₁ t (mix x U V)) (mix x (absorb S₁ t U) (absorb S₁ t V)) := by
  have y:=(C₀.strong a hc nw.lengths).reg hc
  have z:=(C₀.strong b₀ hc nw.lengths).reg hc
  intro o
  rw [absorb,absorb,absorb,centerMix,o.mixAt,p.linear t i _ _ y z x o]
  simp only [Spot.mixAt,Spot.oneGet]
  dsimp only [mix,pair]
  grind

theorem formula (i:0≤t) (a:CGraph c b d e U) (o:Spot c b d e) :
    o.get (absorb S₁ t U)=point S₁ o U t+(1-point S₁ o (unit R) t)*U.trunk 0 := by
  by_cases z : 0<t
  · rw [pointPos _ _ _ z,pointPos _ _ _ z,absorb,center,o.mixAt,
      p.linear t i _ _ (a.reg hc nw) (unitReg _ _ _ _) _ o,o.mixAt,o.oneGet]
    grind
  rw [show t=0 by grind,p.initialGraph a o,pointZero,pointZero,o.oneGet]
  grind

theorem preservesOne (i:0≤t) : Same c b d e (absorb S₁ t (unit R)) (unit R) := by
  intro o
  rw [p.formula hc nw i (unitGraph hc _ _ _ _) o,o.oneGet,show (unit R).trunk 0=1 by rfl]
  grind

variable (rr:0≤r) (cp:0<c)
include rr cp

theorem positiveGraph (i:0≤t) (a:CGraph c b d e U) (v:Each c b d e U) :
    Each c b d e (absorb S₁ t U) := by
  apply posOf
  intro o
  have h : 0≤U.trunk 0:=v.1 0 ⟨le_refl _,nw.lengths.1⟩
  have g:=((p.live hc nw rr cp o).range t i).2
  rw [p.formula hc nw i a o]
  have :=p.positiveAt (a.reg hc nw) v o t
  have :=mul_nonneg (show 0≤1-point S₁ o (unit R) t by grind) h
  grind (ematch:=0)

theorem contractGraph (i:0≤t) (a:CGraph c b d e U) (b₀:CGraph c b d e V)
    (v:Close c b d e ε U V) :
    Close c b d e ε (absorb S₁ t U) (absorb S₁ t V) := by
  intro o
  by_cases z : 0<t
  · have h : -ε≤U.trunk 0-V.trunk 0 ∧ U.trunk 0-V.trunk 0≤ε :=
      v (.trunk 0 ⟨le_refl _,nw.lengths.1⟩)
    have u:=a.reg hc nw
    have w:=b₀.reg hc nw
    have g:=((p.live hc nw rr cp o).range t i).2
    have k:=p.dominated (regMix (-1) u w) v.size o t
    rw [pointPos _ _ (mix (-1) U V) z,p.linear t i _ _ u w _ o,o.mixAt] at k
    rw [p.formula hc nw i a o,p.formula hc nw i b₀ o,pointPos _ _ U z,pointPos _ _ V z]
    have y : 0≤1-point S₁ o (unit R) t := by grind
    have :=mul_le_mul_of_nonneg_left h.1 y
    have :=mul_le_mul_of_nonneg_left h.2 y
    grind (ematch:=0)
  rw [show t=0 by grind,p.initialGraph a o,p.initialGraph b₀ o]
  exact v o

omit cp in
theorem uniqueGraph (q:Killed c b d e r W S₂) (i:0≤t) (a:CGraph c b d e U) :
    Same c b d e (absorb S₁ t U) (absorb S₂ t U) := by
  intro o
  rw [absorb,absorb,o.mixAt,o.mixAt,Semigroup.unique p.toSemigroup q.toSemigroup hc nw rr a i o]
end Killed
#print axioms Killed.contractGraph

end Stopped

