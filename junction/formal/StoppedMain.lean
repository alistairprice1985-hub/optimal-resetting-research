import StoppedPositive
import JunctionLinkZero
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R}

variable {V₀ V₁ : Nat → Arbor.Tree R}

variable {N : Ultra R}


open Short.RI.Occ
variable {w₀ w₁ w₂ : R → R} {E₀ E₁ E₂ : Obs R}

open Prism.JunctionLink
theorem family (hc : CompleteUnit R) (g₀ : Medium w₀ w₁ w₂ b c d e K) :
    ∃ Q : R → R → Obs R → R,∀ r,0≤r → PositiveLaw w₀ w₁ w₂ b c d e r (Q r) ∧
      ∀ x,Expected (Q r) x ↔ x=physicalMean g₀ hc r := by
  classical
  obtain ⟨p,q,u⟩:=g₀.floor
  obtain ⟨i,j,k,l,m⟩:=g₀.lengths
  have h:=graph p i j k q u l m
  have y (r : R) : ∃ M, 0≤r → PositiveLaw w₀ w₁ w₂ b c d e r M := by
    by_cases t : 0≤r
    · obtain ⟨a,z⟩:=existence hc h t
      exact ⟨a,fun _=>z⟩
    exact ⟨fun _ _=>0,fun w=>False.elim (t w)⟩
  refine ⟨fun r=>Classical.choose (y r),?_⟩
  intro r a
  have t:=Classical.choose_spec (y r) a
  exact ⟨t,(canonical hc g₀).occupation _ a _ t.toLaw⟩

/-- The expected-time optimization problem is realized for each medium.
    Its rate curve is common to all weak stopped laws. -/
theorem realized (hc : CompleteUnit R) (g₀ : Medium w₀ w₁ w₂ b c d e K) :
    Result g₀ hc (physicalMean g₀ hc) ∧
    ∃ Q : R → R → Obs R → R,∀ r,0≤r → PositiveLaw w₀ w₁ w₂ b c d e r (Q r) ∧
      Expected (Q r) (physicalMean g₀ hc r) := by
  obtain ⟨Q,i⟩:=family hc g₀
  exact ⟨canonical hc g₀,Q,fun _ h=>⟨(i _ h).1,((i _ h).2 _).mpr rfl⟩⟩
#print axioms family
#print axioms realized

end Stopped
