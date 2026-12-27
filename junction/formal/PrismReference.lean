import PrismRoad
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {x₀ y₀ : Arm R}

theorem realValues (hk : 0<K) (p s v w x y r : R) :
    real (1*p)+real (K*s)*real (K⁻¹*x)+real (K*v)*real (K⁻¹*y)+
    real (K*w)*(real (K*r)*real (K⁻¹*x)*real (K⁻¹*y)) =
      real (p+s*x+(v+w*(r*x))*y) := by
  rw [←quantities hk]
  apply Bridge.ext <;> simp <;> grind

theorem road (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (hk : 0<K) (hr : 0<r) (eq : 2*(φ₁ r+φ₂ r)=3)
    (x : Modal K r n U x₀) (y : Modal K r n V y₀) :
    ∃ q : Model R, q.x=x₀ ∧ q.y=y₀ ∧ Reference q (K*r) (m 0 r) ∧ Raw q (K*r) n ∧
      ∀ t,0<t → Bridge.mean q (real (K*t))=real (m 0 t) := by
  obtain ⟨P',S',V',W',p,s,v,w⟩ := routes p₀ hc hk hr eq
  let q : Model R := ⟨P',S',V',W',x₀,y₀⟩
  have h (t : R) (i : 0<t) : m 0 t=(P t).v+(T t).S.v*(U t).v+
      ((High.via (T₁ t) (T₂ t)).v+(High.both (T₁ t) (T₂ t)).v*(t*(U t).v))*(V t).v := by
    have a := p₀.jets t i
    rw [←(combine hc p₀.solution.1.lengths.2.2.1 p₀.first p₀.second p₀.path i).2.2] at a
    exact congrArg Jet.v a
  refine ⟨q,rfl,rfl,⟨fun _ => ⟨p.growth,s.growth,v.growth,w.growth⟩,
    p.radial,s.radial,v.radial,w.radial,x.modes,y.modes,?_⟩,
    ⟨p.entire,s.entire,v.entire,w.entire,x.tails,y.tails⟩,?_⟩
  · dsimp only [q]
    rw [h r hr,p.anchor,s.anchor,v.anchor,w.anchor,x.value,y.value]
    exact (quantities hk _ _ _ _ _ _ _).symm
  intro t i
  unfold Bridge.mean
  dsimp only [q]
  rw [h t i,p.axis t i,s.axis t i,v.axis t i,w.axis t i,x.axis t i,y.axis t i]
  exact realValues hk _ _ _ _ _ _ _

#print axioms road

end Prism
