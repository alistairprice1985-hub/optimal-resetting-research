import StoppedTranslate
import StoppedExcursion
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

theorem fit (hc : CompleteUnit R) (q : Network c b d e W)
    (p : Domain w₀ w₁ w₂ b c d e r E₀ E₁ E₂) :
    Approach c b d e (readObs b c E₂) := by
  obtain ⟨l,t,u,v⟩:=q.lengths
  obtain ⟨i,j,k,m⟩:=p.regular
  let z:=(readObs b c E₂).trunk 0
  intro a h
  obtain ⟨Y,y,Y',f,f₀,f₁,f₂,f₃,f₄⟩:=patchRev hc l j z h
  obtain ⟨Z,z',Z',g,g₀,g₁,g₂,g₃,g₄⟩:=patchRev hc t i z h
  obtain ⟨D,d',D',w,w₀',w₁',w₂',w₃',w₄'⟩:=patch hc u k z h
  obtain ⟨T,t',T',o,o₀,o₁,o₂,o₃,o₄⟩:=patch hc v m z h
  refine ⟨⟨Y,Z,D,T⟩,⟨y,z',d',t'⟩,⟨Y',Z',D',T'⟩,
    ⟨f,g,w,o,?_,?_,w₃',o₃⟩,f₄,g₄,w₄',o₄⟩
  · obtain ⟨l₁,l₂,l₃⟩:=p.image
    unfold rev at f₀ f₁ g₀ g₁
    constructor <;>dsimp only <;>grind (ematch := 0)
  change Y 0=0
  unfold z readObs at f₀
  dsimp only at f₀
  grind
#print axioms fit

end Stopped
