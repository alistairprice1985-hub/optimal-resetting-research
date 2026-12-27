import SwitchUniform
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


def ZeroAt (F : FieldFn R) : FieldFn R := fun t X _ => F t X 0

theorem quotient (u : Reg F) (v : Reg G) :
    ∃ D : FieldFn R, Reg D ∧ Eventually (fun t => ∀ X, Cube X → ∀ r, 0≤r →
      D t X r*(1+t*G t X r)=F t X r) := by
  refine ⟨_,u.mul v.normal,v.one.map ?_⟩
  intro t _ h X p r l
  have := h X p r l
  have e : 1/(1+t*G t X r)*(1+t*G t X r)=1 := denom (by grind)
  have := congrArg (·*F t X r) e
  grind

theorem doubleRatio (u : Reg F) (v : Reg G) (w : Reg J) :
    ∃ C Y T : FieldFn R, Reg T ∧ Eventually (fun t => ∀ X, Cube X → ∀ r, 0≤r →
      C t X r*(1+t*G t X r)=F t X r-G t X r ∧
      Y t X r*(1+t*C t X 0)=C t X r-C t X 0 ∧
      Y t X r=(F t X r-G t X r-t*J t X r)-
        (F t X 0-G t X 0-t*J t X 0)+t*T t X r) := by
  obtain ⟨C,b,c⟩ := quotient (u.sub v) v
  have z := b.sample 0 (le_refl _)
  obtain ⟨Y,d,e⟩ := quotient (b.sub z) z
  have a := w.sub (b.mul v)
  have h := (a.sub (a.sample 0 (le_refl _))).sub (d.mul z)
  refine ⟨C,Y,_,h,(c.and e).map ?_⟩
  rintro t _ ⟨m,n⟩ X p r l
  refine ⟨m X p r l,n X p r l,?_⟩
  have := m X p r l; have := m X p 0 (le_refl _); have := n X p r l
  grind

theorem reduceRatio {a b c d j L s n : R}
    (p : 0<L) (z : 0<1+t*b) (e : n=(1+t*a)*L) (g : j*d=(1+t*b)*L)
    (m0 : s*n=d) (c0 : c*(1+t*b)=a-b) :
    (1+t*c)*(j*s)=1 := by
  apply cancelR (mul_pos z p)
  have := congrArg (·*(j*s)) e
  have := congrArg (·*j) m0
  have := congrArg (·*(t*L*j*s)) c0
  grind

theorem normalizeRatio {b c d j s m : R}
    (p : 0<j) (l : (1+t*b)*(j*s)=1) (e : (1+t*c)*(j*m)=1)
    (z : d*(1+t*c)=b-c) : (1+t*d)*s=m := by
  have pos : 0<1+t*c ∨ 1+t*c<0 := by
    by_cases h : 1+t*c=0
    · rw [h] at e; grind
    grind
  have id : (1+t*d)*(1+t*c)=1+t*b := by
    have := congrArg (·*t) z; grind
  have eq := congrArg (·*(j*s)) id
  have v : ((1+t*d)*s-m)*(1+t*c)*j=0 := by grind
  have := cancelR p (show ((1+t*d)*s-m)*(1+t*c)*j=0*j by grind)
  rcases pos with q|q
  · have := cancelR q (show ((1+t*d)*s-m)*(1+t*c)=0*(1+t*c) by grind); grind
  have := cancelR (show 0< -(1+t*c) by grind)
      (show ((1+t*d)*s-m)* -(1+t*c)=0* -(1+t*c) by grind)
  grind

#print axioms doubleRatio
end Path
end Switch.Design
