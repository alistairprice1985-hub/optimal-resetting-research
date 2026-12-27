import Semigroup
import SemigroupAlive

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

theorem Frame.mono (D₀ : Frame c b d e r W) (N:Ultra R) (t:R)
    (p : RegTree c b d e U) (q : RegTree c b d e V) (i : BelowG c b d e U V) :
    BelowG c b d e (D₀.flow N t U) (D₀.flow N t V) := by
  have j : Each c b d e (mix (-1) V U) := by
    apply posOf
    intro o
    rw [o.mixAt]
    have := i o
    grind
  intro o
  have k := posAt (D₀.flowPositive N t (regMix (-1) q p) j) o
  rw [D₀.linear N t (-1) q p o,o.mixAt] at k
  grind

theorem Frame.unitOrder (D₀ : Frame c b d e r W) (N:Ultra R) (t:R) :
    Each c b d e (D₀.flow N t (unit R)) ∧ BelowG c b d e (D₀.flow N t (unit R)) (unit R) := by
  refine ⟨D₀.flowPositive N t (unitReg _ _ _ _) (posOf (by intro q;rw [q.oneGet];grind)),?_⟩
  intro o
  rw [o.oneGet]
  apply (D₀.flowLim N t (unitReg _ _ _ _) o).le (Lim.const N 1)
  apply D₀.event
  exact fun h v => ((D₀.walk _ (unitReg _ _ _ _) h v).unitControl v (D₀.start _ _) _ o).2.1

theorem Frame.unitRight (D₀ : Frame c b d e r W) (N:Ultra R) (cp : 0<c)
    (p : 0<t) (i : 0<ε) :
    ∃ a:R,0<a ∧ Close c b d e ε (D₀.flow N t (unit R)) (D₀.flow N (a+t) (unit R)) := by
  obtain ⟨b₁,j,k⟩ := splitTol p (show (0:R)<2 by grind)
  obtain ⟨δ,l,w⟩ := (D₀.unitStrong N cp j).continuous D₀
    (show 0≤b₁+1 by grind) i
  obtain ⟨a,m,g,o⟩ := smaller l (zero_lt_one (R:=R))
  refine ⟨a,m,?_⟩
  intro q
  have x := D₀.unitCompose N cp j (le_of_lt j) q
  have y := D₀.unitCompose N cp j (show 0≤b₁+a by grind) q
  rw [show b₁+b₁=t by grind] at x
  rw [show b₁+(b₁+a)=a+t by grind] at y
  rw [x,y]
  exact w N b₁ (b₁+a) (le_of_lt j) (by grind) (by grind) (by grind) q

def Mass (c b d e:R) (T:R → Arbor.Tree R → Arbor.Tree R) :=
  ∀ t:R,0<t → ∀ q:Spot c b d e,∀ z:R, q.get (T t (unit R))≤z ↔
    ∀ U,C₀ c b d e U → Each c b d e U → BelowG c b d e U (unit R) → q.get (T t U)≤z

theorem Frame.mass (D₀ : Frame c b d e r W) (N:Ultra R) (cp : 0<c) :
    Mass c b d e (D₀.flow N) := by
  intro t p o z
  constructor
  · intro x U u _ y
    have k := (u.strong D₀.comp D₀.net.lengths).reg D₀.comp
    exact le_trans (D₀.mono N t k (unitReg _ _ _ _) y o) x
  intro x
  by_cases h : o.get (D₀.flow N t (unit R))≤z
  · exact h
  obtain ⟨a,i,w⟩ := D₀.unitRight N cp p
    (show 0<(o.get (D₀.flow N t (unit R))-z)/2 by grind)
  have u := (D₀.unitStrong N cp i).c₀ D₀.comp D₀.net.lengths
  obtain ⟨v,y⟩ := D₀.unitOrder N a
  have j := x _ u v y
  rw [←D₀.unitCompose N cp i (le_of_lt p) o] at j
  have := w o
  grind

end Stopped
