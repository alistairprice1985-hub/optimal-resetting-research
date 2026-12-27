import ArborMajor
import ArborSeries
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

def pair (a : R) (f g : R → R) := fun x => f x+a*g x
def mix (a : R) (U V : Arbor.Tree R) : Arbor.Tree R :=
  ⟨pair a U.trunk V.trunk,pair a U.bridge V.bridge,pair a U.back V.back,pair a U.side V.side⟩

theorem combine (p : Equation c b d e s W U V H) (q : Equation c b d e s W J T Z)
    (hc : CompleteUnit R) (a : R) :
    Equation c b d e s W (mix a U J) (mix a V T) (mix a H Z) := by
  refine ⟨p.trunk.combine q.trunk hc a (fun _ => rfl),
    p.bridge.combine q.bridge hc a (fun _ => rfl),
    p.back.combine q.back hc a (fun _ => rfl),p.side.combine q.side hc a (fun _ => rfl),?_,?_,?_⟩
  · obtain ⟨⟨_,_⟩,_,_,_⟩:=p.joined
    obtain ⟨⟨_,_⟩,_,_,_⟩:=q.joined
    constructor <;> dsimp only [mix,pair] <;>grind
  · dsimp only [mix,pair];rw [p.target,q.target];grind
  dsimp only [mix,pair];rw [p.reflecting.1,q.reflecting.1,p.reflecting.2,q.reflecting.2];grind

def refuel (s r v : R) (f : R → R) := fun x => (s-r)*f x+r*v
def feed (s r : R) (U : Arbor.Tree R) : Arbor.Tree R :=
  ⟨refuel s r (U.back 0) U.trunk,refuel s r (U.back 0) U.bridge,
   refuel s r (U.back 0) U.back,refuel s r (U.back 0) U.side⟩

theorem feedMix (s r a : R) (U V : Arbor.Tree R) :
    feed s r (mix a U V)=mix a (feed s r U) (feed s r V) := by
  unfold mix feed
  congr 1 <;>funext x <;>unfold refuel pair <;>grind

theorem refuelReg (h : Reg L f) (s r v : R) : Reg L (refuel s r v f) :=
  (h.scale _).add (regularC _)

theorem feedReg (h : RegTree c b d e U) (s r : R) : RegTree c b d e (feed s r U) :=
  ⟨refuelReg h.trunk _ _ _,refuelReg h.bridge _ _ _,refuelReg h.back _ _ _,refuelReg h.side _ _ _⟩

def Track (c b d e s r : R) (W : Arbor.Tree R) (P : Nat → Arbor.Tree R) :=
  ∀ n, ∃ H, Equation c b d e s W (feed s r (P n)) (P (n+1)) H

theorem Track.mixIn (p : Track c b d e s r W P) (q : Track c b d e s r W Q)
    (hc : CompleteUnit R) (a : R) : Track c b d e s r W (fun n => mix a (P n) (Q n)) := by
  intro n
  obtain ⟨H,k⟩:=p n
  obtain ⟨J,m⟩:=q n
  dsimp only;rw [feedMix]
  exact ⟨_,combine k m hc a⟩

theorem Track.shift (p : Track c b d e s r W P) :
    Track c b d e s r W (fun n => P (n+1)) := fun n => p (n+1)
#print axioms Track.mixIn

end Stopped
