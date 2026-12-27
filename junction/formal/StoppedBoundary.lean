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

theorem pin (p : Domain w₀ w₁ w₂ b c d e r E₀ E₁ E₂) :
    Joined c b (center (readObs b c E₀)) (readDer b c E₁) := by
  obtain ⟨x,y,z⟩:=p.values
  obtain ⟨i,j⟩:=p.balance
  constructor <;>dsimp only [center,mix,pair,readObs,rev,unit,readDer] <;>grind

theorem wire (hc : CompleteUnit R) (q : Network c b d e (oriented b c w₀ w₁ w₂))
    (p : Domain w₀ w₁ w₂ b c d e r E₀ E₁ E₂) (s : R) :
    Equation c b d e s (oriented b c w₀ w₁ w₂)
      (mix (-1) (feed s r (center (readObs b c E₀))) (readObs b c E₂))
      (center (readObs b c E₀)) (readDer b c E₁) := by
  obtain ⟨l,t,u,v⟩:=q.lengths
  have a:=p.post
  have b':=p.pre
  have a':=p.back
  have d':=p.side
  rw [←p.values.1] at a b' a' d'
  let z := (readObs b c E₀).trunk 0
  refine ⟨sendRev (ρ:=fun x=>w₀ (b+x)) hc l q.trunk a s z,sendRev (ρ:=w₀) hc t q.bridge b' s z,
    send hc u q.back a' s z,send hc v q.side d' s z,pin p,?_,p.reflect⟩
  dsimp only [center,mix,pair,unit]
  grind

theorem regulated (hc : CompleteUnit R) (q : Network c b d e W)
    (p : Domain w₀ w₁ w₂ b c d e r E₀ E₁ E₂) :
    RegTree c b d e (readObs b c E₀) ∧ RegTree c b d e (readObs b c E₂) := by
  obtain ⟨l,t,u,v⟩:=q.lengths
  obtain ⟨⟨_,i⟩,⟨_,j⟩,⟨_,k⟩,⟨_,m⟩⟩:=p.regular
  exact ⟨⟨regRev (p.post.first.reg hc),regRev (p.pre.first.reg hc),p.back.first.reg hc,
    p.side.first.reg hc⟩,regRev (regD j hc l),regRev (regD i hc t),regD k hc u,regD m hc v⟩
#print axioms wire

end Stopped
