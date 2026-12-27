import ArborMean
import ArborFactor
import ArborMix
import ArborStrict
import ArborLong
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open YLow Bridge
variable {x' : Jet R}

/-- Either an absent reflector or the actual jet of a regulated
    segment solver. No spectral data are required. -/
def Reflector (ρ : R → R) (L K s : R) (x : Jet R) :=
  (L=0 ∧ x=High.zeroJ R) ∨
    ∃ (p : Short.RI.Segment ρ L K) (d : Solver p), x=d.model.X s

theorem Reflector.checked (t : Reflector ρ L K s x') (p : 0<s) :
    Admittance s x' ∧ Spatial K x' := by
  rcases t with ⟨_,rfl⟩|⟨q,u,rfl⟩
  · have b : Weights s 0 0 0 := blank (K:=(0:R)) (y:=0) p (le_refl _) (le_refl _)
      (by grind) (by grind)
    refine ⟨b.mixture rfl (by unfold High.zeroJ; dsimp; grind)
      (by unfold High.zeroJ; dsimp; grind),0,fun _ => 0,?_,?_,?_⟩
    · unfold High.zeroJ; dsimp; grind
    · intro t a b; unfold High.zeroJ; dsimp; have i : t=0 := (by grind); rw [i]; grind
    intro a b c _
    unfold High.zeroJ
    dsimp; grind
  exact ⟨(solverAtoms u p).mixture rfl (by
    change -(-u.model.loss s)=_
    grind) rfl,spatial u p⟩

def LocalPath (w₁ w₂ : R → R) (d e K b c s : R) (m : Table R) :=
  ∀ r, 0<r → r≤s →
    ∃ (P S Cₐ Sₐ Sc u v : Jet R),
      Offset K P ∧ YLow.Segment K 1 S ∧ YLow.Segment K 1 Cₐ ∧
      YLow.Segment K b Sₐ ∧ YLow.Segment K c Sc ∧
      Reflector w₁ d K r u ∧ Reflector w₂ e K r v ∧
      YLow.mean r P S (times Cₐ Sc) (times Sₐ Sc) u v = jet m r

variable {w₀ w₁ w₂ : R → R} {m : Table R}
theorem problemOfSpeed (hc : CompleteUnit R) (h : Density 1 w₀)
    (hb : 0≤b) (hl : 0<c) (j : b+c=1) (p : Density d w₁) (q : Density e w₂)
    (a : 0≤d) (z : 0≤e) (ct : 32000*K*s=1)
    (u : ∀ r, 0<r → Mean w₀ w₁ w₂ b c d e r (m 0 r))
    (v : LocalPath w₁ w₂ d e K b c s m) :
    Problem (oriented b c w₀ w₁ w₂) c b d e s K m := by
  have g := graph h hb hl j p q a z
  have w := fromMean g hc u
  refine ⟨g,j,ct,w,⟨fun _ i _ => Arbor.positive w hc g i hl,?_⟩⟩
  intro r i l
  obtain ⟨P,S,Cₐ,Sₐ,Sc,y,x,f,k,n,b1,c1,t,r',u'⟩ := v r i l
  obtain ⟨v1,v2⟩ := t.checked i
  obtain ⟨u1,u2⟩ := r'.checked i
  exact ⟨b,P,S,Cₐ,Sₐ,Sc,y,x,by grind,f,k,n,b1,c1,v1,v2,u1,u2,u'⟩

#print axioms problemOfSpeed

end Arbor
