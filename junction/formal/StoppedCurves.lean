import StoppedContraction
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


structure Curve (L : R) (F f G : R → R) : Prop where
  pos : Pr L F f
  spd : Pr L f G

structure Shape (c b d e : R) (U V J : Arbor.Tree R) : Prop where
  tr : Curve c U.trunk V.trunk J.trunk
  br : Curve b U.bridge V.bridge J.bridge
  ba : Curve d U.back V.back J.back
  si : Curve e U.side V.side J.side
  join : Joined c b U V
  end0 : U.trunk 0=0
  tip : V.back d=0 ∧ V.side e=0

theorem Shape.reg (w : Shape c b d e U V J) (hc : CompleteUnit R) :
    RegTree c b d e U ∧ RegTree c b d e J :=
  ⟨⟨w.tr.pos.reg hc,w.br.pos.reg hc,w.ba.pos.reg hc,w.si.pos.reg hc⟩,
    w.tr.spd.ok,w.br.spd.ok,w.ba.spd.ok,w.si.spd.ok⟩

theorem scalar (v : Clock d r h) (w : 1≤u) (x₁ : a=1 ∨ a= -1) (x₂ : -C≤y ∧ y≤C)
    (x₃ : -B≤x ∧ x≤B) (x₄ : -B≤z ∧ z≤B) (x₅ : 0≤C)
    (neg : (C+2*r*B)*h+a*(x-t)<0) :
    0+a*(y-u*(h⁻¹*t-((h⁻¹-r)*x+r*z)))≤h⁻¹*((C+2*r*B)*h+a*(x-t)) := by
  let D:=(C+2*r*B)*h+a*(x-t)
  have k : h⁻¹*h=1:=Field.inv_mul_cancel (by have :=v.pos;grind)
  have m : a*(z-x)≤2*B := by rcases x₁ with rfl|rfl <;>grind
  have i:=mul_le_mul_of_nonneg_left m v.charge
  have j : a*y≤C:=by rcases x₁ with rfl|rfl <;>grind
  have p : -(a*(h⁻¹*t-((h⁻¹-r)*x+r*z))) ≤ h⁻¹*D-C := by
    have :=congrArg (fun q => q*(C+2*r*B)) k
    dsimp only at this
    unfold D
    grind (ematch := 0)
  have q:=mul_le_mul_of_nonneg_left p (show 0≤u by grind)
  have l:=mul_nonneg (show 0≤u-1 by grind)
    (show 0≤C-h⁻¹*D by
      have :=mul_nonneg (le_of_lt v.inv) (show 0≤ -D by unfold D;grind)
      grind (ematch := 0))
  change _≤h⁻¹*D
  grind (ematch := 0)

def protect (a D : R) (f g : R → R) := fun x => D+a*(f x-g x)

theorem Curve.guard {φ : R → R} (v : Clock d r h) (l : 0≤C) (m : a=1 ∨ a= -1)
    (i : -B≤z ∧ z≤B) (j : within L B F) (k : within L C G) (p : Curve L F f G)
    (q : Poisson L h⁻¹ ρ (refuel h⁻¹ r z F) φ g) :
    Arbor.Edge L (protect a ((C+2*r*B)*h) F φ) (protect a 0 f g) := by
  have b:=(Pr.const v.hc ((C+2*r*B)*h)).plus ((p.pos.minus q.position v.hc).scale v.hc a) v.hc
  have d':=(Pr.const v.hc 0).plus ((p.spd.minus q.slope v.hc).scale v.hc a) v.hc
  exact ⟨q.length,b,_,_,d',v.inv,
    fun x t => scalar v (q.floor x t) m (k x t) (j x t) i l⟩
#print axioms Curve.guard

end Stopped
