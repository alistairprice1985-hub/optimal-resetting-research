import TaperSkew
import TaperDefect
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

variable {P s₀ V A₀ : R → R}

def reset (r x : R) := 1+r*x

def firstPart (q A S : R) := A*(1-q)+q*S
def weight (t d : R) (s a : R → R) (y : R) :=
  firstPart (skew d y) (reset (rate t d y) (a y)) (reset (rate t d y) (s y))

def initial (d b t : R) (P s v a : R → R) (y : R) :=
  b*t*d^2*P y*(1+skew d y)+weight t d s a y+
    skew d y*reset (rate t d y) (v y)-(1+skew d y)

def ideal (d b t : R) (P s v a : R → R) (y : R) :=
  initial d b t P s v a y*(plusY y*weight t d s a y)⁻¹

theorem weightEq (t d : R) (s a : R → R) (y : R) :
    weight t d s a y=1+denom t d s a y := by
  unfold weight denom firstPart reset;grind

theorem initialEq (d b t : R) (P s v a : R → R) (y : R) :
    initial d b t P s v a y=
      b*t*d^2*P y*(1+skew d y)+rate t d y*a y+
         (skew d y*rate t d y)*(s y+v y-a y) := by
  unfold initial weight firstPart reset;grind

theorem algebra (t u v d η θ r q b P a s x : R)
    (e : t*u*(η+θ)=v^2*t*d^2*(1+q))
    (f : t*u*(u-η)=v^2*r) (g : t*u*(d*v-θ)=v^2*(q*r)) :
    t*u*(b*P*(η+θ)+(u-η)*a+(d*v-θ)*(s+x-a))=
      v^2*(b*t*d^2*P*(1+q)+r*a+q*r*(s+x-a)) := by
  rw [show t*u*(b*P*(η+θ)+(u-η)*a+(d*v-θ)*(s+x-a))=
    b*P*(t*u*(η+θ))+t*u*(u-η)*a+t*u*(d*v-θ)*(s+x-a) by grind,e,f,g];grind

theorem numeratorEq (l : 0<plusY y) (r : 0<lessY y)
    (d b t : R) (P s v a : R → R) :
    t*plusY y*numer d b P s v a y=(lessY y)^2*initial d b t P s v a y := by
  obtain ⟨i,j,k⟩:=crossEq t _ _ d _ _ _ _ (etaId l d) (thetaId l d) (rateId r t d) (skewId l d)
  rw [initialEq]
  exact algebra _ _ _ _ _ _ _ _ _ _ _ _ _ i j k

namespace FieldData
variable (m₀ : FieldData S δ n P s₀ V A₀ b α h) (w₀ : Window S δ n D d t h)
include m₀ w₀
theorem weightBound (w : S y) : 1≤2*weight t d s₀ A₀ y ∧ weight t d s₀ A₀ y≤2 := by
  have := (m₀.mainDenom w₀).bound w
  have := w₀.cap
  rw [weightEq]
  grind

theorem idealEq (w : S y) :
    ideal d b t P s₀ V A₀ y*(plusY y*weight t d s₀ A₀ y)=initial d b t P s₀ V A₀ y := by
  have v:=m₀.weightBound w₀ w
  have j:=mul_pos (w₀.side w).1 (show 0<weight t d s₀ A₀ y by grind)
  unfold ideal
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]

theorem divideMain (w : S y) (e : numer d b P s₀ V A₀ y=
    α*(plusY y+f y)*(1+denom t d s₀ A₀ y)) :
    (lessY y)^2*ideal d b t P s₀ V A₀ y=t*α*(1+y+f y) := by
  have q:=w₀.side w
  have v:=m₀.weightBound w₀ w
  have j:=mul_pos q.1 (show 0<weight t d s₀ A₀ y by grind)
  have i:=numeratorEq q.1 q.2 d b t P s₀ V A₀
  rw [e,←weightEq,←m₀.idealEq w₀ w] at i
  change (lessY y)^2*ideal d b t P s₀ V A₀ y=t*α*(plusY y+f y)
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_right j).mp <;> grind
end FieldData

end Optical.Taper
