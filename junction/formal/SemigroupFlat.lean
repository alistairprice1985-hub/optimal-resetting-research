import SemigroupShift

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

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R}
namespace Semigroup
variable (p : Semigroup c b d e r W S₁) (q : Semigroup c b d e r W S₂)
variable (hc : CompleteUnit R) (nw : Network c b d e W)

include p q hc nw
theorem flat (i : C₀ c b d e U) (j : C₀ c b d e V)
    (a₀ : Acts c b d e r W U V) (z : 0≤a) (g : a≤t) (l : 0<ε) :
    thin (fun h => a+h≤t →
      Close c b d e (h*ε) (curve S₁ S₂ t U a) (curve S₁ S₂ t U (a+h))) := by
  obtain ⟨η,m,k⟩ := splitTol l (show (0:R)<3 by grind)
  obtain ⟨δ,w,x⟩ := regularCurve p q hc nw j z g m
  have a₁ : 0≤t-a := by grind
  have u := q.preserves (t-a) a₁ _ i
  have v := q.preserves (t-a) a₁ _ j
  have s₀ := p.shift hc nw u v (q.actsAt hc nw i j a₀ a₁) m
  have t₀ := q.shift hc nw i j a₀ m
  have e₀ : thin (fun h:R => 0<h ∧ h≤δ) := ⟨δ,w,fun _ y o => ⟨y,o⟩⟩
  apply initial.enlarge _ _ (initial.pair _ _ (initial.pair _ _ s₀ t₀) e₀)
  rintro h ⟨⟨y,f⟩,o,d₀⟩ n
  have z₀ : 0≤a+h := by grind
  have hp : 0≤t-(a+h) := by grind
  have d₁ := x (a+h) z₀ n (by grind) (by grind)
  have d₂ := y a z
  have d₃ := f _ hp
  rw [show t-(a+h)+h=t-a by grind] at d₃
  have u₁ := ((q.preserves _ hp _ i).strong hc nw.lengths).reg hc
  have v₁ := ((q.preserves _ hp _ j).strong hc nw.lengths).reg hc
  have d₄ := p.contract _ z₀ _ _ ((u.strong hc nw.lengths).reg hc) (regMix h u₁ v₁)
    _ (le_of_lt (mul_pos o m)) d₃
  intro a₂
  have eq₁ := d₁ a₂
  have eq₂ := d₂ a₂
  have eq₃ := d₄ a₂
  rw [p.linear _ z₀ _ _ u₁ v₁ h a₂,a₂.mixAt] at eq₃
  rw [a₂.mixAt] at eq₂
  unfold curve at eq₁ ⊢
  have := mul_le_mul_of_nonneg_left eq₁.1 (le_of_lt o)
  have := mul_le_mul_of_nonneg_left eq₁.2 (le_of_lt o)
  have := congrArg (fun z => h*z) k
  grind (ematch:=0)

end Semigroup
end Stopped
