import SwitchMixed
import SwitchMoment
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}

variable {κ : R} {p q : Nat → R}

variable {w : Law R} {f : (Nat → R) → R → R}


structure Linearized (κ : R) (as : List R) (p : Nat → R) (w : Law R) (f : (Nat → R) → R → R)
    (A B D : FieldFn R) : Prop where
  a : Reg A
  b : Reg B
  d : Reg D
  eq : ∀ t X r, 0≤r →
    numerator (full κ as) (blend p w t X) t r=(1+t*A t X r)*prod as r ∧
    κ*denominator (full κ as) (blend p w t X) t r=(1+t*B t X r)*prod as r ∧
    A t X r-B t X r=f X r-f X (-κ)+t*D t X r

theorem first (k : 0<κ) (v : Faster κ as) (h : Tangent κ as f) :
    ∃ p w A B D, Eventually (fun t => ∀ X, Cube X → Positive (full κ as) (blend p w t X)) ∧
       Linearized κ as p w f A B D := by
  obtain ⟨p,p0,q0⟩ := baseline k v
  obtain ⟨w,u,s⟩ := h
  have l := v.positive k
  obtain ⟨_,dT,_,dTr,eT⟩ := (expQ κ l).1
  obtain ⟨P,Q⟩ := expMix κ l (w:=fun _ => p) (fun _ => .fixed _)
  obtain ⟨_,dM,_,dMr,eM⟩ := P
  obtain ⟨_,dR,_,dRr,eR⟩ := Q
  obtain ⟨N,U⟩ := expMix κ l u
  obtain ⟨n,dN,nr,dNr,eN⟩ := N
  obtain ⟨j,dJ,jr,dJr,eJ⟩ := U
  have a := (Reg.rate.mul dRr).add jr
  have b := (Reg.fixed κ).mul ((Reg.rate.mul (dTr.sub dMr)).sub nr)
  have d := (dRr.sub ((Reg.fixed κ).mul (dTr.sub dMr))).add
    (Reg.rate.mul (dJr.add ((Reg.fixed κ).mul dNr)))
  refine ⟨p,w,_,_,_,positive p0 u (fun X => (s X).1),a,b,d,?_⟩
  intro t X r m
  have t2 := (eT t X r m).2
  have m2 := (eM t X r m).2
  have r2 := (eR t X r m).2
  obtain ⟨n0,n2⟩ := eN t X r m
  obtain ⟨j0,j2⟩ := eJ t X r m
  have id0 := q0 r
  have id1 := baseNumerator k id0
  have lin := (s X).2 r m
  unfold numerator denominator
  rw [blendEq]
  unfold mixQ at *
  refine ⟨?_,?_,?_⟩
  · have := congrArg (·*t) j0
    grind
  · have := congrArg (·*κ) t2
    have := congrArg (·*κ) m2
    have := congrArg (·*κ) id0
    have := congrArg (·*(t*κ)) n0
    have := congrArg (·*prod as r) (invId k)
    grind
  apply cancelR (prodPos l m)
  have := congrArg (·*κ) n0
  have := congrArg (·*κ) n2
  grind

#print axioms first
end Path
end Switch.Design
