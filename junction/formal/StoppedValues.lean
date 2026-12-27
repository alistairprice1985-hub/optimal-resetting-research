import StoppedTranslate
import StoppedDecay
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

noncomputable def Frame.see (D₀ : Frame c b d e r W) (N : Ultra R) (t : R) (E : Obs R) : R :=
  open Classical in
  if RegTree c b d e (readObs b c E) then D₀.avg N (readObs b c E) t else 0

theorem Frame.agree (D₀ : Frame c b d e r W) (N : Ultra R) (t : R)
    (p : RegTree c b d e (readObs b c E₀)) : D₀.see N t E₀=D₀.avg N (readObs b c E₀) t := by
  unfold Frame.see
  rw [if_pos p]

theorem Frame.surv (D₀ : Frame c b d e r W) (N : Ultra R) :
    survival (D₀.see N)=D₀.avg N (unit R) := by
  funext t
  exact D₀.agree N t (E₀:=constant 1) (unitReg _ _ _ _)

theorem Frame.startLaw (D₀ : Frame c b d e r W) (N : Ultra R) :
    survival (D₀.see N) 0=1 := by
  rw [D₀.surv,D₀.origin N (unitReg _ _ _ _)]
  rfl

theorem boundSize (p : Bound b c d e B E₀) : Size c b d e B (readObs b c E₀) :=
  ⟨fun _ i => p.post _ (revIn i),fun _ i => p.pre _ (revIn i),p.back,p.side⟩

theorem Frame.bounds (D₀ : Frame c b d e r W) (N : Ultra R)
    (p : Bound b c d e B E₀) (i : 0≤t) (l : 0<B) :
    -(B*survival (D₀.see N) t)≤D₀.see N t E₀ ∧ D₀.see N t E₀≤B*survival (D₀.see N) t := by
  rw [D₀.surv]
  by_cases a : RegTree c b d e (readObs b c E₀)
  · rw [D₀.agree N t a]
    exact D₀.cut N a (boundSize p) i
  have :=mul_nonneg (le_of_lt l) (((D₀.live N).range t i).1)
  unfold Frame.see
  rw [if_neg a];grind
#print axioms Frame.bounds

end Stopped
