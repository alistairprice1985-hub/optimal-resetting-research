import VariationCov
import VariationSmooth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
open Correct

theorem tilt (p : 0<x) (d : 0<y) (i : 0<t*(x*q*z-r*(x*y))) :
    0<t*(q*y⁻¹*z-r) := by
  have h := Field.mul_inv_cancel (show y≠0 by grind)
  apply (mul_lt_mul_iff_of_pos_left (mul_pos p d)).mp
  rw [Semiring.mul_zero,show x*y*(t*(q*y⁻¹*z-r))=t*(x*q*z-r*(x*y)) by grind]
  exact i

theorem Series.tilted (p : Series a c b X Y) (o : Data a c b v A C B f)
    (i : Nat) (up : ∀ j k,i≤j → j≤k → t*v j≤t*v k) (j : t*v i<t*v (i+1))
    (hr : 0<x) : 0<t*osc X Y i x := by
  obtain ⟨U,V,h,g,rfl⟩ := p.src
  have nn := le_of_lt hr
  have ua := total (h i x nn) ((entire o.ea i).pos nn)
  have va := total (g i x nn) ((entire o.ec i).pos nn)
  have ya := total (p.den i x nn) ((entire o.eb i).pos nn)
  have du := scaled (entire o.ea i) hr (A:=U (i+1)) (h (i+1))
  have dv := scaled (entire o.ec i) hr (A:=V (i+1)) (g (i+1))
  have dy := scaled (entire o.eb i) hr (A:=Y (i+1)) (p.den (i+1))
  let e := fun j => term (repeated a i) x j-term (repeated c i) x j
  have l₁ : Lim (partialSum e) (U i x-V i x) :=
    (ua.sub va).congr (fun n=>(partialDiff _ _ n).symm) rfl
  have l₂ : Lim (partialSum (weighted e)) (x*(U (i+1) x-V (i+1) x)) :=
    (du.sub dv).congr (fun n=>(partialWeighted _ _ n).symm) (by grind)
  have bp (j : Nat) : 0<term (repeated b i) x j := mul_pos (iterate o.bp _ _) (power_pos hr _)
  have co (j : Nat) : e j=v (i+j)*term (repeated b i) x j := by
    have := congrArg (fun t=>t*x^j) (o.expanded i j)
    unfold e term
    grind
  have yp := lt_of_lt_of_le (iterate o.bp (i+1) 0) ((p.den (i+1)).low nn)
  exact tilt hr yp (signed (v:=fun j=>v (i+j)) bp co
    (fun j k l=>up _ _ (by omega) (by omega)) j l₁ ya l₂ dy)
end Variation
