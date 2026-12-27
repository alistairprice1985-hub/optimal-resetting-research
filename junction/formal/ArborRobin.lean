import ArborIV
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

variable {Y : R → R}

theorem Poisson.combine (p : Poisson L s ρ u F f) (q : Poisson L s ρ h G g)
    (hc : CompleteUnit R) (a : R) (e : ∀ x, Y x=u x+a*h x) :
    Poisson L s ρ Y (fun x => F x+a*G x) (fun x => f x+a*g x) := by
  have k := p.slope.plus (q.slope.scale hc a) hc
  rw [show (fun x => ρ x*(s*F x-u x)+a*(ρ x*(s*G x-h x)))=
      (fun x => ρ x*(s*(F x+a*G x)-Y x)) by funext x; rw [e]; grind] at k
  exact ⟨p.length,p.floor,p.position.plus (q.position.scale hc a) hc,k⟩

/-- The endpoint Robin condition is transported into an affine
    relation at x=0. Its slope has the sign needed for recursive use. -/
def Robin (L s : R) (ρ u : R → R) (a b c d : R) :=
  ∀ x : R, ∃ F f, Poisson L s ρ u F f ∧ F 0=x ∧ f 0=d-c*x ∧ f L=b-a*F L

theorem robin (hc : CompleteUnit R) (l : 0≤L) (p : Density L ρ)
    (hs : 0≤s) (v : Reg L u) (ha : 0≤a) (b : R) :
    ∃ c d, 0≤c ∧ Robin L s ρ u a b c d := by
  obtain ⟨F,f,r,j,k⟩ := particular hc l p hs v
  obtain ⟨C,m,i,x,y,z,w⟩ := homogeneous hc l p hs zero_le_one (le_refl _)
  obtain ⟨S,n,o,e,g,t,q⟩ := homogeneous hc l p hs (le_refl _) zero_le_one
  let B := n L+a*S L
  let A := m L+a*C L
  let D := b-f L-a*F L
  have u1 : 0<B := by have := mul_nonneg ha t; unfold B; grind
  have u2 : 0≤A := by have := mul_nonneg ha z; unfold A; grind
  have eq : B*B⁻¹=1 := Field.mul_inv_cancel (by grind)
  refine ⟨A*B⁻¹,D*B⁻¹,mul_nonneg u2 (le_of_lt (inv_pos_iff.mpr u1)),?_⟩
  intro X
  let Y := D*B⁻¹-A*B⁻¹*X
  have β : B*Y=D-A*X := by
    have := congrArg (fun k => D*k) eq
    have := congrArg (fun k => A*X*k) eq
    unfold Y
    grind
  have t1 := r.combine i hc X (Y:=u) (by intro; grind)
  have t2 := t1.combine o hc Y (Y:=u) (by intro; grind)
  refine ⟨_,_,t2,by grind,by unfold Y; grind,?_⟩
  unfold B D A at β
  grind

#print axioms robin

end Arbor
