import SemigroupLife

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

/-- Put the absorbed mass back at the target. -/
def absorb (S₁:R → Arbor.Tree R → Arbor.Tree R) (t:R) (U:Arbor.Tree R) :=
  mix (U.trunk 0) (S₁ t (center U)) (unit R)

theorem centerMix (a:R) (U V:Arbor.Tree R) :
    center (mix a U V)=mix a (center U) (center V) := by
  unfold center mix unit
  congr 1 <;>funext x <;>unfold pair <;>grind

theorem Spot.centerAt (o:Spot c b d e) (U:Arbor.Tree R) :
    o.get (center U)=o.get U-U.trunk 0 := by
  rw [center,o.mixAt,o.oneGet];grind

theorem C₀.unshift (p:C₀ c b d e U) (x:R) :
    center (mix x U (unit R))=U := by
  have eq: (mix x U (unit R)).trunk 0=x := by
    dsimp only [mix,pair,unit];rw [p.tip];grind
  rw [center,eq];cases U
  unfold mix;congr 1 <;>funext y <;>unfold pair <;>grind

namespace Killed
variable (p:Killed c b d e r W S₁)
include p
theorem target (i:0≤t) (a:CGraph c b d e U) :
    (absorb S₁ t U).trunk 0=U.trunk 0 := by
  dsimp only [absorb,mix,pair,unit]
  rw [(p.preserves _ i _ a).tip]
  grind

theorem unshifted (i:0≤t) (a:CGraph c b d e U) :
    center (absorb S₁ t U)=S₁ t (center U) :=
  (p.preserves _ i _ a).unshift _

theorem preservesGraph (i:0≤t) (a:CGraph c b d e U) :
    CGraph c b d e (absorb S₁ t U) := by
  rw [CGraph,p.unshifted i a]
  exact p.preserves _ i _ a

theorem initialGraph (a:CGraph c b d e U) :
    Same c b d e (absorb S₁ 0 U) U := by
  intro o
  rw [absorb,o.mixAt,p.identity _ a o,o.centerAt,o.oneGet]
  grind

theorem composeGraph (i:0≤s) (j:0≤t) (a:CGraph c b d e U) :
    Same c b d e (absorb S₁ (s+t) U) (absorb S₁ t (absorb S₁ s U)) := by
  intro o
  rw [absorb,absorb,p.target i a,p.unshifted i a,o.mixAt,o.mixAt,p.compose _ _ i j _ a o]

theorem continuousGraph (a:CGraph c b d e U) (l:0≤M) (k:0<ε) :
    ∃ δ:R,0<δ ∧ ∀ s t:R, 0≤s → s≤t → t≤M → t≤s+δ →
      Close c b d e ε (absorb S₁ s U) (absorb S₁ t U) := by
  obtain ⟨δ,z,y⟩:=p.continuous _ a M ε l k
  refine ⟨δ,z,?_⟩
  intro s t i j w v o
  have := y _ _ i j w v o
  rw [absorb,absorb,o.mixAt,o.mixAt]
  grind (ematch:=0)

theorem generatorGraph (a:CGraph c b d e U) (b₀:C₀ c b d e V) :
    (∀ ε:R,0<ε → thin (fun t => Close c b d e (t*ε) (absorb S₁ t U) (mix t U V))) ↔
      Acts c b d e r W (center U) V := by
  rw [←p.generator _ _ a b₀]
  have eq (t ε:R) :
      Close c b d e (t*ε) (absorb S₁ t U) (mix t U V) ↔
      Close c b d e (t*ε) (S₁ t (center U)) (mix t (center U) V) := by
    constructor <;>intro y o <;>have g:=y o <;>
      simp only [absorb,Spot.mixAt,Spot.centerAt,Spot.oneGet] at g ⊢ <;>grind (ematch:=0)
  simp only [eq]
end Killed
#print axioms Killed.generatorGraph

end Stopped

