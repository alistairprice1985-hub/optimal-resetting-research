import OpticLayer
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI
variable {σ l ρ : R → R} {F G : R → C R}
structure Profile (L : R) (σ l ρ : R → R) : Prop where
  len : 0≤L
  pos : ∀ t,0<t → t<L → 0≤σ t ∧ 0≤l t
  inv : ∀ t,0<t → t<L → σ t*ρ t=1
  deriv : Pr L ρ (fun t => 2*l t)
  slope : CP L (fun t => real (l t)) (fun t => real (σ t*(l t^2-1)))
theorem profileFlux {l : R} (i : s*r=1) :
    real (2*l)*v+real r*(real (s^2)*(real 1-z*z)*u)=
    real s*(real (2*l)*(real r*v)-(z*z-real 1)*u) := by
  have a : ∀ b : C R,real s*(real r*b)=b := by
    intro b
    apply Bridge.ext <;> simp only [mulRe,mulIm,realRe,realIm] <;> grind
  have e : real r*(real (s^2)*(real 1-z*z)*u)=real s*(real r*(real s*((real 1-z*z)*u))) := by
    apply Bridge.ext <;> simp only [mulRe,mulIm,realRe,realIm] <;> grind
  rw [e,a]
  have m : real s*(real (2*l)*(real r*v)-(z*z-real 1)*u)=
      real (2*l)*(real s*(real r*v))-real s*((z*z-real 1)*u) := by
    apply Bridge.ext <;> simp only [mulRe,mulIm,subRe,subIm,realRe,realIm] <;> grind
  rw [m,a];apply Bridge.ext <;> simp <;> grind
theorem Profile.layer (p : Profile L σ l ρ) (hc : CompleteUnit R)
    (i : CP L F (fun t => real 0-G t))
    (j : CP L G (fun t => real (σ t^2)*(real 1-z*z)*F t)) :
    Layer L z σ l F (fun t => real (ρ t)*G t) := by
  refine ⟨p.len,p.pos,p.slope,?_,?_⟩
  · apply i.change
    intro t a b
    have := p.inv t a b
    apply Bridge.ext <;> simp <;> grind
  apply ((CP.scalar hc p.deriv).times j hc).change
  intro t a b
  exact profileFlux (p.inv t a b)
#print axioms Profile.layer
end Optical
