import SemigroupKilled

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R}
namespace Semigroup
variable (p : Semigroup c b d e r W S₁) (q : Semigroup c b d e r W S₂)
variable (hc : CompleteUnit R) (nw : Network c b d e W)

include p hc nw
theorem shift (i : C₀ c b d e U) (j : C₀ c b d e V) (a : Acts c b d e r W U V)
    (l : 0<ε) :
    thin (fun h => ∀ s:R,0≤s →
      Close c b d e (h*ε) (S₁ (s+h) U) (mix h (S₁ s U) (S₁ s V))) := by
  have x := (p.generator _ _ i j).mpr a ε l
  have g : thin (fun h:R => 0<h) := ⟨1,zero_lt_one,fun _ y _ => y⟩
  have k := nw.lengths
  apply initial.enlarge _ _ (initial.pair _ _ x g)
  rintro h ⟨m,y⟩ s z
  have u := ((p.preserves h (le_of_lt y) U i).strong hc k).reg hc
  have v := (i.strong hc k).reg hc
  have w := (j.strong hc k).reg hc
  have f := p.contract s z _ _ u (regMix h v w) _ (le_of_lt (mul_pos y l)) m
  intro o
  rw [show s+h=h+s by grind (ematch:=0),p.compose h s (le_of_lt y) z _ i o,
    ←p.linear _ z U V v w h o]
  exact f o

theorem actsAt (i : C₀ c b d e U) (j : C₀ c b d e V) (a : Acts c b d e r W U V)
    (l : 0≤s) : Acts c b d e r W (S₁ s U) (S₁ s V) := by
  apply (p.generator _ _ (p.preserves _ l _ i) (p.preserves _ l _ j)).mp
  intro ε t
  obtain ⟨δ,k,u⟩ := p.shift hc nw i j a t
  refine ⟨δ,k,?_⟩
  intro h y m o
  rw [←p.compose s h l (le_of_lt y) _ i o]
  exact u h y m s l o

include q
def curve (S₁ S₂:R → Arbor.Tree R → Arbor.Tree R) (t:R) (U : Arbor.Tree R) (s:R) :=
  S₁ s (S₂ (t-s) U)


theorem regularCurve (i : C₀ c b d e U) (j : 0≤a) (g : a≤t) (l : 0<ε) :
    ∃ δ:R,0<δ ∧ ∀ z:R, 0≤z → z≤t → a-δ≤z → z≤a+δ →
      Close c b d e ε (curve S₁ S₂ t U a) (curve S₁ S₂ t U z) := by
  obtain ⟨η,m,k⟩ := splitTol l (show (0:R)<2 by grind (ematch:=0))
  have z := le_trans j g
  have y := q.preserves (t-a) (by grind (ematch:=0)) U i
  obtain ⟨δ,d₁,u⟩ := p.continuous _ y t η z m
  obtain ⟨τ,w₁,v⟩ := q.continuous _ i t η z m
  obtain ⟨e₁,x,o,f⟩ := smaller d₁ w₁
  refine ⟨e₁,x,?_⟩
  intro b₀ n₀ t₀ a₁ a₂
  have m₀ : Close c b d e η (S₁ a (S₂ (t-a) U)) (S₁ b₀ (S₂ (t-a) U)) := by
    rcases (show a≤b₀ ∨ b₀≤a from le_total) with h|h
    · exact u _ _ j h t₀ (by grind (ematch:=0))
    exact (u _ _ n₀ h g (by grind (ematch:=0))).flip
  have m₁ : Close c b d e η (S₂ (t-a) U) (S₂ (t-b₀) U) := by
    rcases (show a≤b₀ ∨ b₀≤a from le_total) with h|h
    · exact (v (t-b₀) (t-a) (by grind (ematch:=0)) (by grind (ematch:=0)) (by grind (ematch:=0)) (by grind (ematch:=0))).flip
    exact v (t-a) (t-b₀) (by grind (ematch:=0)) (by grind (ematch:=0)) (by grind (ematch:=0)) (by grind (ematch:=0))
  have m₂ := p.contract _ n₀ _ _ ((y.strong hc nw.lengths).reg hc)
    (((q.preserves (t-b₀) (by grind (ematch:=0)) U i).strong hc nw.lengths).reg hc) _
    (le_of_lt m) m₁
  exact (m₀.chain m₂).weaken (by grind (ematch:=0))

end Semigroup
end Stopped
