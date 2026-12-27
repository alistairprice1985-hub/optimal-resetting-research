import SemigroupFixed
import SemigroupCompact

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
theorem agreeImage (i : C₀ c b d e U) (j : C₀ c b d e V)
    (a₀ : Acts c b d e r W U V) (l : 0≤t) : Same c b d e (S₁ t V) (S₂ t V) := by
  apply equality
  intro ε w
  obtain ⟨δ,d₁,d₂⟩ := splitTol w (show (0:R)<2 by grind)
  obtain ⟨h,x,k⟩ := initial.pair _ _ (p.shift hc nw i j a₀ d₁) (q.shift hc nw i j a₀ d₁)
  obtain ⟨y,z⟩ := k h x (le_refl _)
  intro o
  have u := y t l o
  have v := z t l o
  rw [o.mixAt,agreeAt p q hc nw i j a₀ l o,
    agreeAt p q hc nw i j a₀ (show 0≤t+h by grind) o] at u
  rw [o.mixAt] at v
  have := congrArg (fun q => h*q) d₂
  constructor
  · apply (mul_le_mul_iff_of_pos_left x).mp;grind (ematch:=0)
  apply (mul_le_mul_iff_of_pos_left x).mp;grind (ematch:=0)

theorem unique (rr : 0≤r) (i : C₀ c b d e U) (l : 0≤t) :
    Same c b d e (S₁ t U) (S₂ t U) := by
  obtain ⟨D₁⟩ := frame hc nw rr
  have v := (i.strong hc nw.lengths).reg hc
  obtain ⟨V,h⟩ := D₁.resolvent v
  have j := h.strong.c₀ hc nw.lengths
  have u := j.sub i
  have a := h.strong.reg hc
  intro o
  have b₀ := agreeImage p q hc nw j u h l o
  rw [p.linear _ l _ _ a v (-1) o,q.linear _ l _ _ a v (-1) o,o.mixAt,o.mixAt,
    agreeAt p q hc nw j u h l o] at b₀
  grind

end Semigroup

theorem Killed.uniqueMass (p : Killed c b d e r W S₁) (q : Killed c b d e r W S₂)
    (hc : CompleteUnit R) (nw : Network c b d e W) (rr : 0≤r) (j : 0<t) :
    Same c b d e (S₁ t (unit R)) (S₂ t (unit R)) := by
  intro o
  apply le_antisymm
  · apply (p.mass t j o _).mpr
    intro U a b₀ k
    rw [Semigroup.unique p.toSemigroup q.toSemigroup hc nw rr a (le_of_lt j) o]
    exact (q.mass t j o _).mp (le_refl _) U a b₀ k
  apply (q.mass t j o _).mpr
  intro U a b₀ k
  rw [Semigroup.unique q.toSemigroup p.toSemigroup hc nw rr a (le_of_lt j) o]
  exact (p.mass t j o _).mp (le_refl _) U a b₀ k

#print axioms Semigroup.unique
#print axioms Killed.uniqueMass
end Stopped
