import StoppedValues
import StoppedDynkin
import StoppedFit
import StoppedBoundary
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

theorem witness (hc : CompleteUnit R) (q : Network c b d e (oriented b c w₀ w₁ w₂))
    (p : Domain w₀ w₁ w₂ b c d e r E₀ E₁ E₂) :
    Witness c b d e r (oriented b c w₀ w₁ w₂) (readObs b c E₀) (readObs b c E₂) :=
  ⟨(regulated hc q p).1,(regulated hc q p).2,fit hc q p,fun s => ⟨_,wire hc q p s⟩⟩

theorem rule (D₀ : Frame c b d e r (oriented b c w₀ w₁ w₂)) (N : Ultra R)
    (p : Domain w₀ w₁ w₂ b c d e r E₀ E₁ E₂) (l : 0≤t) :
    Integral (fun s => D₀.see N s E₂) t
      (D₀.see N t E₀+(1-survival (D₀.see N) t)*E₀.post c-E₀.pre 0) := by
  have a:=witness D₀.comp D₀.net p
  have i:=a.dynkin D₀ N l
  rw [show (fun s=>D₀.see N s E₂)=D₀.avg N (readObs b c E₂) by
    funext s; exact D₀.agree _ _ a.img,D₀.agree N t a.arg,D₀.surv]
  have y : (readObs b c E₀).trunk 0=E₀.post c:=by
    change E₀.post (c-0)=_
    rw [show c-0=c by grind]
  have z : (readObs b c E₀).back 0=E₀.pre 0:=p.values.1
  unfold Frame.mean at i
  rw [D₀.origin N a.arg,D₀.origin N (unitReg _ _ _ _),y,z,show (unit R).back 0=1 by rfl] at i
  have k :
      D₀.avg N (readObs b c E₀) t-E₀.post c*D₀.avg N (unit R) t-(E₀.pre 0-E₀.post c*1)=
      D₀.avg N (readObs b c E₀) t+(1-D₀.avg N (unit R) t)*E₀.post c-E₀.pre 0:=by grind
  rw [k] at i
  exact i

theorem law (D₀ : Frame c b d e r (oriented b c w₀ w₁ w₂)) (N : Ultra R) :
    Law w₀ w₁ w₂ b c d e r (D₀.see N) := by
  refine ⟨D₀.startLaw N,?_,?_,fun _ _ _ i j k => D₀.bounds N k i j,
    fun _ _ _ p _ h => rule D₀ N p h⟩
  · rw [D₀.surv]
    exact fun t i => ((D₀.live N).range t i).1
  rw [D₀.surv]
  exact (D₀.live N).dec
#print axioms law

end Stopped
