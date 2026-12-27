import ArborSeries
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

variable {F' G' f' g' : R → R}

def remainder (t a : R) (F G H : R → R) := fun x => F x-G x+a*t*H x

def source (t a : R) (F G H J : R → R) := fun x =>
  remainder t a F G H x+(a+1)*t^2*J x

theorem shifted (p : Poisson L s ρ u F f) (t : R) :
    Poisson L (s+t) ρ (fun x => u x+t*F x) F f := by
  refine ⟨p.length,p.floor,p.position,?_⟩
  rw [show (fun x => ρ x*((s+t)*F x-(u x+t*F x)))=(fun x => ρ x*(s*F x-u x)) by
    funext x; grind]
  exact p.slope

theorem residual (p : Poisson L (s+t) ρ u F f) (q : Poisson L s ρ h G g)
    (r : Poisson L s ρ G G' g') (hc : CompleteUnit R) (a : R) :
    Poisson L (s+t) ρ (source t a u h G G')
      (remainder t (a+1) F G G') (remainder t (a+1) f g g') := by
  have e := p.combine (shifted q t) hc (-1) (Y:=fun x => u x-(h x+t*G x))
    (by intro; grind)
  have v := e.combine (shifted r t) hc ((a+1)*t) (Y:=source t a u h G G')
    (by intro; unfold source remainder; grind)
  rw [show (fun x => F x+ -1*G x+(a+1)*t*G' x) = remainder t (a+1) F G G' by
    funext; unfold remainder; grind,
    show (fun x => f x+ -1*g x+(a+1)*t*g' x) = remainder t (a+1) f g g' by
    funext; unfold remainder; grind] at v
  exact v

def remT (t a : R) (U V H : Tree R) : Tree R :=
  ⟨remainder t a U.trunk V.trunk H.trunk,remainder t a U.bridge V.bridge H.bridge,
    remainder t a U.back V.back H.back,remainder t a U.side V.side H.side⟩

def srcT (t a : R) (U V H J : Tree R) : Tree R :=
  ⟨source t a U.trunk V.trunk H.trunk J.trunk,source t a U.bridge V.bridge H.bridge J.bridge,
    source t a U.back V.back H.back J.back,source t a U.side V.side H.side J.side⟩

variable {U V W H J P Q F₁ G₁ : Tree R}

theorem Equation.remainder (p : Equation c b d e (s+t) W U V H)
    (q : Equation c b d e s W F₁ G₁ J) (r : Equation c b d e s W G₁ P Q)
    (hc : CompleteUnit R) (a : R) :
    Equation c b d e (s+t) W (srcT t a U F₁ G₁ P)
      (remT t (a+1) V G₁ P) (remT t (a+1) H J Q) := by
  refine ⟨residual p.trunk q.trunk r.trunk hc _,residual p.bridge q.bridge r.bridge hc _,
    residual p.back q.back r.back hc _,residual p.side q.side r.side hc _,?_,?_,?_⟩
  · obtain ⟨⟨_,_⟩,_,_,_⟩ := p.joined
    obtain ⟨⟨_,_⟩,_,_,_⟩ := q.joined
    obtain ⟨⟨_,_⟩,_,_,_⟩ := r.joined
    constructor <;> dsimp only [remT,Arbor.remainder] <;> grind
  · dsimp only [remT,Arbor.remainder]
    rw [p.target,q.target,r.target]
    grind
  dsimp only [remT,Arbor.remainder]
  rw [p.reflecting.1,q.reflecting.1,r.reflecting.1,p.reflecting.2,q.reflecting.2,r.reflecting.2]
  grind

#print axioms Equation.remainder

end Arbor
