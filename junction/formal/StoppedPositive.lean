import StoppedLaw
import StoppedFunctional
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

def joinTests (a : R) (X Y : Obs R) : Obs R :=
  ⟨pair a X.pre Y.pre,pair a X.post Y.post,pair a X.back Y.back,pair a X.side Y.side⟩
def admissible (b c d e : R) (X : Obs R) := RegTree c b d e (readObs b c X)

/-- A positive linear functional on regulated observables for each time.
    On that space, values off the graph carry no weight. -/
structure PositiveLaw (w₀ w₁ w₂ : R → R) (b c d e r : R) (M : R → Obs R → R)
    : Prop extends Law w₀ w₁ w₂ b c d e r M where
  initial : ∀ X,admissible b c d e X → M 0 X=X.back 0
  nonnegative : ∀ t,0≤t → ∀ X,admissible b c d e X → Each c b d e (readObs b c X) → 0≤M t X
  linear : ∀ t,0≤t → ∀ X Y,admissible b c d e X → admissible b c d e Y →
    ∀ a,M t (joinTests a X Y)=M t X+a*M t Y

theorem positive (D₀ : Frame c b d e r (oriented b c w₀ w₁ w₂)) (N : Ultra R) :
    PositiveLaw w₀ w₁ w₂ b c d e r (D₀.see N) := by
  refine ⟨law D₀ N,?_,?_,?_⟩
  · intro X p
    rw [D₀.agree N 0 p,D₀.origin N p]
    rfl
  · intro t i X p a
    rw [D₀.agree N _ p]
    exact D₀.positive N i p a
  intro t i X Y p q a
  have g : RegTree c b d e (readObs b c (joinTests a X Y)):=mixReg p q a
  rw [D₀.agree N _ g,D₀.agree N _ p,D₀.agree N _ q]
  exact D₀.affine N i p q a

theorem existence (hc : CompleteUnit R) (q : Network c b d e (oriented b c w₀ w₁ w₂)) (i : 0≤r) :
    ∃ M,PositiveLaw w₀ w₁ w₂ b c d e r M := by
  obtain ⟨D₀⟩:=frame hc q i
  obtain ⟨N⟩:=free (R:=R)
  exact ⟨_,positive D₀ N⟩
#print axioms existence

end Stopped
