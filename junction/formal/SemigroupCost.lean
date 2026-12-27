import SemigroupSites

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

def tariff (r C B τ h l x y : R) :=
  τ+B*((x-y)*(x-y)+x*h+y*l)+r*C*(h+l)*(x+y)

structure Budget (r C B τ h l : R) : Prop where
  rate : 0≤r
  amp : 0<C
  fee : 0<B
  base : 0<τ
  scale : 4*B*τ=C^2
  west : 0<h
  east : 0<l

namespace Budget
variable (o : Budget r C B τ h l)
include o

theorem major (a : 0≤x) (b : 0≤y) : C*(x-y)≤tariff r C B τ h l x y ∧
    C*(y-x)≤tariff r C B τ h l x y ∧ 0≤tariff r C B τ h l x y := by
  have w := o.west
  have e := o.east
  have j := o.fee
  have t := o.scale
  have v := mul_nonneg (le_of_lt j) (show 0≤x*h+y*l by
    have := mul_nonneg a (le_of_lt w);have := mul_nonneg b (le_of_lt e);grind)
  have u := mul_nonneg (mul_nonneg (mul_nonneg o.rate (le_of_lt o.amp))
    (show 0≤h+l by grind)) (show 0≤x+y by grind)
  have left : C*(x-y)≤τ+B*((x-y)*(x-y)) := by
    apply (mul_le_mul_iff_of_pos_left j).mp
    have := sq_nonneg (a:=2*B*(x-y)-C)
    grind
  have right : C*(y-x)≤τ+B*((x-y)*(x-y)) := by
    apply (mul_le_mul_iff_of_pos_left j).mp
    have := sq_nonneg (a:=2*B*(x-y)+C)
    grind
  unfold tariff;grind

theorem compare (x y:R) :
    tariff r C B τ h l x (y+l)≤tariff r C B τ h l (x+h) (y+l) ∨
    tariff r C B τ h l (x+h) y≤tariff r C B τ h l (x+h) (y+l) := by
  have w := o.west
  have e := o.east
  have v := mul_nonneg (mul_nonneg o.rate (le_of_lt o.amp))
    (show 0≤h+l by grind)
  by_cases a : y+l≤x+h
  · left
    have := mul_nonneg (le_of_lt (mul_pos o.fee w)) (show 0≤x+h-(y+l) by grind)
    have := mul_nonneg v (le_of_lt w)
    unfold tariff;grind
  right
  have := mul_nonneg (le_of_lt (mul_pos o.fee e)) (show 0≤y+l-(x+h) by grind)
  have := mul_nonneg v (le_of_lt e)
  unfold tariff;grind

theorem balance (x y:R) :
    h⁻¹*tariff r C B τ h l x (y+l)+l⁻¹*tariff r C B τ h l (x+h) y+
      2*r*C*(h+l)=(h⁻¹+l⁻¹)*tariff r C B τ h l (x+h) (y+l) := by
  have a := congrArg (fun z => z*(2*B*((x+h)-(y+l))+r*C*(h+l)))
    (Field.inv_mul_cancel (a:=h) (by have := o.west;grind))
  have b := congrArg (fun z => z*(2*B*((y+l)-(x+h))+r*C*(h+l)))
    (Field.inv_mul_cancel (a:=l) (by have := o.east;grind))
  unfold tariff
  grind
end Budget

end Stopped
