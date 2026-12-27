import TaperDelta
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

variable {P q₀ H₁ H₂ I J U : R}

theorem ledgerFactor (k : x*q₀=1) (s a : R) :
    x*firstPart q₀ a s=base x s a := by
  unfold firstPart base
  rw [show x*(a*(1-q₀)+q₀*s)=x*a+(s-a)*(x*q₀) by grind,k];grind

theorem ledgerRate (k : x*q₀=1) (u : B*t*d^2=1) (z : B*r=x^2-1) :
    (x-1)*x*(1+q₀)*(t*d^2)=r := by
  rw [show (x-1)*x*(1+q₀)=(x^2-1)+(x-1)*(x*q₀-1) by grind,k,←z,
    show B*r+(x-1)*(1-1)=B*r by grind,show B*r*(t*d^2)=r*(B*t*d^2) by grind,u,
    Semiring.mul_one]

theorem ledgerIdeal (k : x*q₀=1) (u : B*t*d^2=1) (z : B*r=x^2-1)
    (i : I=b*t*d^2*P*(1+q₀)+firstPart q₀ a s+q₀*v-(1+q₀))
    (y U : R) :
    (x-1)*x*I+bottom y x s a*U =
      b*r*P+poly s v a ((x-1)*(1+(1+y)*U)) (x-1)-B*r := by
  have h:=ledgerRate k u z
  have l:=ledgerFactor k s a
  rw [i,show (x-1)*x*(b*t*d^2*P*(1+q₀)+firstPart q₀ a s+q₀*v-(1+q₀))=
    b*P*((x-1)*x*(1+q₀)*(t*d^2))+(x-1)*(x*firstPart q₀ a s)+
      (x-1)*(v*(x*q₀)-x-x*q₀) by grind,h,l,k,z]
  unfold bottom base poly;grind

theorem ledger (k : x*q₀=1) (u : B*t*d^2=1) (z : B*r=x^2-1)
    (i : I=b*t*d^2*P*(1+q₀)+firstPart q₀ a s+q₀*v-(1+q₀))
    (j : J*((1+y)*firstPart q₀ a s)=I)
    (v₀ : 0<bottom y x s a)
    (m₀ : b*r*M=b*r*P+poly s v a H₁ H₂) (U : R) :
    r*(b*M-B)=bottom y x s a*(J+error y x s v a ((x-1)*(1+(1+y)*U)) H₁ H₂+U) := by
  have h:=ledgerIdeal k u z i y U
  have l : bottom y x s a*J=(x-1)*x*I := by
    unfold bottom
    rw [←ledgerFactor k,←j];grind
  have e:=errorEq v₀ v ((x-1)*(1+(1+y)*U)) H₁ H₂
  unfold change at e
  grind

#print axioms ledger

end Optical.Taper
