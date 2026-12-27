import ArborSlope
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

variable {v' q : R → R}

/-- Signed normalized resolvent coefficient v with preceding
    coefficient u and spatial derivative f, in physical units. -/
structure Poisson (L s : R) (ρ u v f : R → R) : Prop where
  length : 0≤L
  floor : ∀ x, Inside L x → 1≤ρ x
  position : Pr L v f
  slope : Pr L f (fun x => ρ x*(s*v x-u x))

/-- A nonnegative comparison profile with −h″ ≤ sρh. -/
structure Trial (L s : R) (ρ h g : R → R) : Prop where
  position : Pr L h g
  nn : Nonneg L h
  upper : ∃ G, Pr L g G ∧ ∀ x, Inside L x → -(s*ρ x*h x)≤G x

def minus (A : R) (u h : R → R) : R → R := fun x => A*u x-h x

theorem Poisson.edge (p : Poisson L s ρ u v' f) (hc : CompleteUnit R)
    (hs : 0<s) (a : Trial L s ρ h g) (b : Nonneg L (minus A u h)) :
    Edge L (minus (2*s*A) v' h) (minus (2*s*A) f g) := by
  obtain ⟨G,d,y⟩ := a.upper
  refine ⟨p.length,(p.position.scale hc _).minus a.position hc,
    _,s,(p.slope.scale hc _).minus d hc,hs,?_⟩
  intro x k t
  have v := p.floor x k
  have j := y x k
  have e := mul_nonneg (mul_nonneg (le_of_lt hs) (show 0≤ρ x by grind)) (b x k)
  have w := mul_nonneg (mul_nonneg (le_of_lt hs) (show 0≤ρ x-1 by grind))
    (show 0≤ -minus (2*s*A) v' h x by grind)
  dsimp only [minus] at *
  grind

theorem Poisson.base (p : Poisson L s ρ u v' f) (hs : 0<s) (b : Nonneg L u) :
    Edge L v' f := by
  refine ⟨p.length,p.position,_,s,p.slope,hs,?_⟩
  intro x k t
  have v := p.floor x k
  have e := mul_nonneg (show 0≤ρ x by grind) (b x k)
  have w := mul_nonneg (mul_nonneg (le_of_lt hs) (show 0≤ρ x-1 by grind))
    (show 0≤ -v' x by grind)
  grind

end Arbor
