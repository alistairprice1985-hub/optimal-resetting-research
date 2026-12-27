import StoppedPatch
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



open Short.RI.Occ
variable {w₀ w₁ w₂ : R → R} {E₀ E₁ E₂ : Obs R}

def readObs (b c : R) (E : Obs R) : Arbor.Tree R :=
  ⟨rev c E.post,rev b E.pre,E.back,E.side⟩

def readDer (b c : R) (E : Obs R) : Arbor.Tree R :=
  ⟨fun x => -rev c E.post x,fun x => -rev b E.pre x,E.back,E.side⟩

theorem activate (hc : CompleteUnit R) (j : 0≤L) (u : ∀ x,Inside L x → 1≤ρ x)
    (p : Pr L F f) (q : Pr L f g) (w : ∀ x,Inside L x → g x=ρ x*(G x+r*(F x-z)))
    (s v : R) : Poisson L s ρ
      (pair (-1) (refuel s r (z+ -v*1) (off v F)) G) (off v F) f := by
  let T:=fun x=>ρ x*(s*off v F x-pair (-1) (refuel s r (z+ -v*1) (off v F)) G x)
  have m (x) (i : Inside L x) : g x=T x := by
    rw [w x i]
    unfold T refuel off pair
    grind
  exact ⟨j,u,offset p hc v,q.eq hc (q.ok.agree (fun x i => (m x i).symm)) m⟩

theorem send (hc : CompleteUnit R) (j : 0≤L) (u : Density L ρ)
    (p : Gen ρ L r z F f G) (s v : R) :
    Poisson L s ρ (pair (-1) (refuel s r (z+ -v*1) (off v F)) G) (off v F) f := by
  obtain ⟨i,g,k,w⟩:=p
  exact activate hc j u.floor i k w s v

theorem sendRev (hc : CompleteUnit R) (j : 0≤L) (u : Density L (rev L ρ))
    (p : Gen ρ L r z F f G) (s v : R) :
    Poisson L s (rev L ρ) (pair (-1) (refuel s r (z+ -v*1) (off v (rev L F))) (rev L G))
      (off v (rev L F)) (fun x=> -rev L f x) := by
  obtain ⟨i,g,k,w⟩:=p
  obtain ⟨i',k'⟩:=Spread.reverse hc i k
  exact activate hc j u.floor i' k' (fun _ h => w _ (revIn h)) s v
#print axioms sendRev

end Stopped
