import BackdropFactors
import BackdropPiece
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)
variable {μ ω : Nat → R} {F G : Triple R}

structure Controlled (S : J2 R) (A x e y : R) (q : C R) : Prop where
  pos : 0≤x
  nn : 0≤y
  value : Size A 9 x S.value
  grad : Size A 9 e S.first
  second : Size A 9 y S.second
  rest : ∃ E,0≤E ∧ E^2≤2*(x*y) ∧ Size A 12 E (S.first-real e) ∧
    Size A 15 E (real e*q-(S.value-real x))

theorem squareId (S : J2 R) (e x ν : R) (f : C R) :
    S.first*(real 1+f*real ν)-S.value*real ν=
      real (e-x*ν)+(S.first-real e)*(real 1+f*real ν)+
      (real e*f-(S.value-real x))*real ν := by
  apply Bridge.ext <;> simp <;> grind

theorem remove (S : J2 R) (u v : C R) (t : R) (i : u*v=real 1) :
    S.first-S.value*(v*real t)=v*(S.first*u-S.value*real t) := by
  rw [show v*(S.first*u-S.value*real t)=S.first*(u*v)-S.value*(v*real t) by
    apply Bridge.ext <;> simp <;> grind,i]
  apply Bridge.ext <;> simp <;> grind

variable {S : J2 R} {ν : R}

theorem squareBound (p : Controlled S A x e y (u-real s))
    (b : 2^80≤A) (g : 0≤ν) (k : ν≤A^15)
    (h : mag (base u s ν)≤A^15) :
    let r := S.first*base u s ν-S.value*real ν
    Size A 75 (2*(e-x*ν)^2+x*y) (r*r) := by
  obtain ⟨E,z,l,v,w⟩ := p.rest
  have d : Witness.Remainder (A^15) E (x*y) (e-x*ν)
      (S.first*base u s ν-S.value*real ν) :=
    ⟨⟨_,_,_,_,v.weaken (by grind) (by omega : 12≤15) (le_refl E) z,
      w,h,g,k,squareId _ _ _ _ _⟩,l⟩
  have a : 32≤A^15 := by
    have := High.pow_mono (show 1≤A by grind) (show 1≤15 by omega)
    grind
  have f := d.bound a (mul_nonneg p.pos p.nn)
  unfold Size at f
  rw [Moments.pow_mul_exp] at f
  exact f

theorem expandedBound (p : Controlled S A x e y (u-real s))
    (b : 2^80≤A) (g : 0≤ν) (k : ν≤A^15)
    (h : mag (base u s ν)≤A^15) (l : Size A 3 1 q) (v : base u s ν*q=real 1)
    (m : 0≤w) : Size A 86 (contribution x e y ν w) (expandedPiece S w ν q) := by
  have z := mul_nonneg p.pos p.nn
  have f := sq_nonneg (a:=e-x*ν)
  have i : 2≤A := by grind
  have a := squareBound p b g k h
  let r := S.first*base u s ν-S.value*real ν
  have c : Size A 81 (2*(e-x*ν)^2+x*y)
      ((S.first-S.value*(q*real ν))*(S.first-S.value*(q*real ν))) := by
    rw [remove S _ _ _ v,show (q*r)*(q*r)=q*q*(r*r) by apply Bridge.ext <;> simp <;> grind]
    exact (l.times l).wproduct a
  have d := ((Size.two i).times l).wproduct c
  have j := (l.wproduct (p.value.mul p.second)).weaken (by grind)
    (by omega : 3+(9+9)≤85) (show x*y≤2*(e-x*ν)^2+x*y by grind) z
  exact (Size.realWeight m).mul (j.weightSum d i (by grind))
#print axioms expandedBound
end Backdrop
end Prism
