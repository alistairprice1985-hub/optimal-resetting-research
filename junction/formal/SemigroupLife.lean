import SemigroupCutoff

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
variable (p:Killed c b d e r W S₁)
include p
theorem lifeAway (o:Spot c b d e) (l:0<t) (j:0<ε) :
    ∃ δ:R,0<δ ∧ ∀ y:R,0≤y → t-δ≤y → y≤t+δ →
      -ε≤life S₁ o y-life S₁ o t ∧ life S₁ o y-life S₁ o t≤ε := by
  obtain ⟨a,g,k⟩:=splitTol l (show (0:R)<2 by grind)
  obtain ⟨h,r₀,w⟩:=p.continuous _ (p.regular a g) t ε (le_of_lt l) j
  obtain ⟨δ,d₁,v,b₁⟩:=smaller r₀ g
  refine ⟨δ,d₁,?_⟩
  intro y _ x z
  have mp : 0≤y-a := by grind
  have tp : 0≤a := le_of_lt g
  have eq (s:R) (i:0≤s) :
      life S₁ o (a+s)=o.get (S₁ s (S₁ a (unit R))) := by
    rw [p.lifePositiveTime _ (show 0<a+s by grind)]
    exact p.propagate a s g i o
  have eq₁:=eq (y-a) mp
  have eq₂:=eq a tp
  rw [show a+(y-a)=y by grind] at eq₁
  rw [show a+a=t by grind] at eq₂
  rw [eq₁,eq₂]
  rcases (show y-a≤a ∨ a≤y-a from le_total) with i|i
  · exact w (y-a) a mp i (by grind) (by grind) o
  exact (w a (y-a) tp i (by grind) (by grind)).flip o

theorem lifeStart (hc:CompleteUnit R) (cp:0<c) (a:o.active) (j:0<ε) :
    ∃ δ:R,0<δ ∧ ∀ y:R,0≤y → y≤δ → -ε≤life S₁ o y-1 ∧ life S₁ o y-1≤ε := by
  obtain ⟨U,i,u,v,w⟩:=Spot.ramp hc cp a
  obtain ⟨h,x,k⟩:=p.continuous U i 1 ε zero_le_one j
  obtain ⟨δ,d₁,g,z⟩:=smaller x (zero_lt_one (R:=R))
  refine ⟨δ,d₁,?_⟩
  intro y b₀ l
  by_cases yy:0<y
  · have m:=(p.mass y yy o _).mp (le_refl _) U i u v
    have y₀:=k 0 y (le_refl _) b₀ (by grind) (by grind) o
    rw [p.identity U i o,w] at y₀
    have up:=(p.bounded y b₀ _ (unitReg _ _ _ _) _ zero_le_one (sizeUnit _ _ _ _)).atSpot o
    rw [p.lifePositiveTime o yy]
    grind (ematch:=0)
  rw [life,if_pos a,point,if_neg yy,o.oneGet]
  grind

theorem lifeContinuous (hc:CompleteUnit R) (cp:0<c) (o:Spot c b d e) (L:R) :
    EdgeC L (life S₁ o) := by
  intro t h ε i
  by_cases k : 0<t
  · obtain ⟨δ,j,m⟩:=p.lifeAway o k i
    exact ⟨δ,j,fun y g=>m y g.1⟩
  rw [show t=0 by have:=h.1;grind]
  by_cases a:o.active
  · obtain ⟨δ,j,m⟩:=p.lifeStart hc cp a i
    refine ⟨δ,j,?_⟩
    intro y l _ z
    rw [show life S₁ o 0=1 by rw [life,if_pos a,pointZero,o.oneGet]]
    exact m _ l.1 (by grind)
  refine ⟨1,zero_lt_one,?_⟩
  intro y _ _ _
  simp only [life,if_neg a]
  grind

variable (hc:CompleteUnit R) (nw:Network c b d e W)
variable (rr:0≤r) (cp:0<c) (q:Potential c b d e r W U (unit R))
include hc nw rr cp
theorem lifeDecay (o:Spot c b d e) : Decay (life S₁ o) := by
  by_cases h:o.active
  · have eq: life S₁ o=point S₁ o (unit R):=by funext t;rw [life,if_pos h]
    rw [eq];exact p.live hc nw rr cp o
  constructor
  · intro x y _ _;simp only [life,if_neg h];exact le_refl _
  intro x _;simp only [life,if_neg h];exact ⟨le_refl _,zero_le_one⟩

include q
theorem lifeMean (o:Spot c b d e) : Lifetime (life S₁ o) (o.get U) := by
  by_cases h:o.active
  · have eq: life S₁ o=point S₁ o (unit R):=by funext t;rw [life,if_pos h]
    rw [eq]
    exact p.lifetimeAt hc nw rr cp q q (unitGraph hc _ _ _ _) (unitEach _ _ _ _) _
  rw [Spot.dead h (q.continuous hc nw)]
  refine ⟨?_,fun _ z=>z _ _ .start⟩
  intro t y f
  have l:=f.high (A:=0) (fun v _=>by rw [life,if_neg h];exact le_refl _)
  grind

theorem positiveMean (o:Spot c b d e) : 0<o.get U ↔ o.active := by
  constructor
  · intro l
    apply Classical.byContradiction
    intro h
    rw [Spot.dead h (q.continuous hc nw)] at l;grind
  intro a
  obtain ⟨δ,j,k⟩:=p.lifeStart hc cp a (show (0:R)<1/2 by grind)
  have y:=(p.lifeMean hc nw rr cp q o).1 _ _ (Lower.step (t:=1/2) .start (le_of_lt j)
    (fun x u v=>by have:=k x u v;grind))
  grind
end Killed
#print axioms Killed.lifeMean
#print axioms Killed.positiveMean

end Stopped

