import SemigroupMass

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

open Short.RI.Occ
variable {w₀ w₁ w₂:R → R}

structure Killed (c b d e r:R) (W:Arbor.Tree R) (T:R → Arbor.Tree R → Arbor.Tree R) :
    Prop extends Semigroup c b d e r W T where
  regular : ∀ t:R,0<t → C₀ c b d e (T t (unit R))
  propagate : ∀ s t:R,0<s → 0≤t → Same c b d e (T (s+t) (unit R)) (T t (T s (unit R)))
  mass : Mass c b d e T

theorem killed (hc : CompleteUnit R)
    (q : Network c b d e (oriented b c w₀ w₁ w₂)) (cp : 0<c) (i : 0≤r) :
    ∃ T M, Killed c b d e r (oriented b c w₀ w₁ w₂) T ∧
      PositiveLaw w₀ w₁ w₂ b c d e r M ∧
      ∀ t X,admissible b c d e X → M t X=(T t (readObs b c X)).back 0 := by
  obtain ⟨D₁⟩ := frame hc q i
  obtain ⟨N₁⟩ := free (R:=R)
  exact ⟨_,_,⟨D₁.semigroup N₁,fun _ j => (D₁.unitStrong N₁ cp j).c₀ hc q.lengths,
    fun _ _ j k => D₁.unitCompose N₁ cp j k,D₁.mass N₁ cp⟩,
    positive D₁ N₁,fun t _ p => D₁.agree N₁ t p⟩

#print axioms killed
end Stopped
