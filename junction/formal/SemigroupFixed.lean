import SemigroupFlat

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

theorem flatConstant {A₁:R → Arbor.Tree R} (hc:CompleteUnit R) (i : 0≤t)
    (f : ∀ a:R,0≤a → a≤t → ∀ ε:R,0<ε → ∃ δ:R,0<δ ∧ ∀ z:R, 0≤z → z≤t →
      a-δ≤z → z≤a+δ → Close c b d e ε (A₁ a) (A₁ z))
    (g : ∀ a:R,0≤a → a≤t → ∀ ε:R,0<ε → thin (fun h =>
      a+h≤t → Close c b d e (h*ε) (A₁ a) (A₁ (a+h)))) :
    Same c b d e (A₁ 0) (A₁ t) := by
  apply equality
  intro ε l
  obtain ⟨η,j,k⟩ := splitTol l (show 0<t+1 by grind (ematch:=0))
  let S : R → Prop := fun a => 0≤a ∧ a≤t ∧ Close c b d e (a*η) (A₁ 0) (A₁ a)
  have s : S 0 := ⟨le_refl _,i,identical rfl (by grind (ematch:=0))⟩
  obtain ⟨x,o,w⟩ := High.boundedLub hc S s (show 0<t+1 by grind (ematch:=0))
    (fun a v => ⟨v.1,by have := v.2.1;grind (ematch:=0)⟩)
  have u := o _ s
  have v := w t (fun _ z => z.2.1)
  have y : Close c b d e (x*η) (A₁ 0) (A₁ x) := by
    have near (δ:R) (p:0<δ) : ∃ a:R,S a ∧ x-δ≤a := by
      apply Classical.byContradiction
      intro bad
      have := w (x-δ) (fun a m => by
        by_cases b₁ : x-δ≤a
        · exact False.elim (bad ⟨a,m,b₁⟩)
        grind (ematch:=0))
      grind (ematch:=0)
    have almost (δ:R) (p:0<δ) : Close c b d e (x*η+δ) (A₁ 0) (A₁ x) := by
      obtain ⟨D,p₀,h⟩ := f x u v δ p
      obtain ⟨a,h₀,b₁⟩ := near D p₀
      have m := o a h₀
      have := mul_le_mul_of_nonneg_right m (le_of_lt j)
      exact (h₀.2.2.chain (h a h₀.1 h₀.2.1 b₁ (by grind (ematch:=0))).flip).weaken (by grind (ematch:=0))
    intro z
    constructor
    · by_cases a : -(x*η)≤z.get (A₁ 0)-z.get (A₁ x)
      · exact a
      have := almost ((-(x*η)-(z.get (A₁ 0)-z.get (A₁ x)))/2) (by grind (ematch:=0)) z
      grind (ematch:=0)
    by_cases a : z.get (A₁ 0)-z.get (A₁ x)≤x*η
    · exact a
    have := almost (((z.get (A₁ 0)-z.get (A₁ x))-x*η)/2) (by grind (ematch:=0)) z
    grind (ematch:=0)
  by_cases b₀ : x=t
  · rw [b₀] at y;exact y.weaken (by grind (ematch:=0))
  obtain ⟨δ,a,h⟩ := g x u v η j
  obtain ⟨b₁,o₁,i₁,u₁⟩ := smaller a (show 0<t-x by grind (ematch:=0))
  have y₁ := h b₁ o₁ (le_of_lt i₁) (by grind (ematch:=0))
  have := o (x+b₁) ⟨by grind (ematch:=0),by grind (ematch:=0),(y.chain y₁).weaken (by grind (ematch:=0))⟩
  grind (ematch:=0)

include p q hc nw
theorem agreeAt (i : C₀ c b d e U) (j : C₀ c b d e V)
    (a₀ : Acts c b d e r W U V) (l : 0≤t) : Same c b d e (S₁ t U) (S₂ t U) := by
  have z := flatConstant (A₁:=curve S₁ S₂ t U) hc l
    (fun _ x y _ v => regularCurve p q hc nw i x y v)
    (fun _ x y _ v => flat p q hc nw i j a₀ x y v)
  intro o
  have h := z o
  unfold curve at h
  rw [show t-0=t by grind (ematch:=0),show t-t=0 by grind (ematch:=0),p.identity _ (q.preserves _ l _ i) o] at h
  have d := ((q.preserves _ (le_refl 0) _ i).strong hc nw.lengths).reg hc
  have a := p.contract _ l _ _ d ((i.strong hc nw.lengths).reg hc) _ (le_refl 0)
    (by intro x; rw [q.identity _ i x];grind (ematch:=0)) o
  grind (ematch:=0)

end Semigroup
end Stopped
