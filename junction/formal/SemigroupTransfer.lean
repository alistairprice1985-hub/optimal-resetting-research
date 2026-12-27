import SemigroupDistance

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

theorem relabel {u v:R → R} (hc : CompleteUnit R) (p : Poisson L s ρ f F g)
    (x : ∀ t,Inside L t → F t=v t) (y : ∀ t,Inside L t → f t=u t) :
    Poisson L s ρ u v g := by
  refine ⟨p.length,p.floor,⟨p.position.ok,?_⟩,?_⟩
  · intro t j
    rw [←x t j,←x 0 ⟨le_refl _,p.length⟩,p.position.eqn t j]
  have eq : ∀ t,Inside L t → ρ t*(s*F t-f t)=ρ t*(s*v t-u t) := by
    intro t i;rw [x t i,y t i]
  exact p.slope.eq hc (p.slope.ok.agree (fun t h => (eq t h).symm)) eq

theorem Acts.transfer (a : Acts c b d e r W U V) (hc : CompleteUnit R)
    (x : Same c b d e U A) (y : Same c b d e V T) : Acts c b d e r W A T := by
  intro s
  obtain ⟨H,p⟩ := a s
  have c₀ := p.trunk.length
  have b₀ := p.bridge.length
  have d₀ := p.back.length
  have e₀ := p.side.length
  have f : U.back 0=A.back 0 := x (.back 0 ⟨le_refl _,d₀⟩)
  have eq : Same c b d e (mix (-1) (feed s r U) V) (mix (-1) (feed s r A) T) := by
    intro q
    rw [q.mixAt,q.mixAt,q.feedAt,q.feedAt,x q,y q,f]
  refine ⟨H,relabel hc p.trunk (fun z j => x (.trunk z j)) (fun z j => eq (.trunk z j)),
    relabel hc p.bridge (fun z j => x (.bridge z j)) (fun z j => eq (.bridge z j)),
    relabel hc p.back (fun z j => x (.back z j)) (fun z j => eq (.back z j)),
    relabel hc p.side (fun z j => x (.side z j)) (fun z j => eq (.side z j)),?_,?_,p.reflecting⟩
  · have h : U.trunk c=A.trunk c := x (.trunk c ⟨c₀,le_refl _⟩)
    have g : U.bridge 0=A.bridge 0 := x (.bridge 0 ⟨le_refl _,b₀⟩)
    have i : U.bridge b=A.bridge b := x (.bridge b ⟨b₀,le_refl _⟩)
    have j : U.side 0=A.side 0 := x (.side 0 ⟨le_refl _,e₀⟩)
    exact ⟨by rw [←h,←g,←j];exact p.joined.fork,by rw [←i,←f];exact p.joined.joint,
      p.joined.forkFlux,p.joined.jointFlux⟩
  have t : U.trunk 0=A.trunk 0 := x (.trunk 0 ⟨le_refl _,c₀⟩)
  exact t.symm.trans p.target

end Stopped
