import SwitchHeight
import SwitchWindows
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

namespace Shape
variable (g : Shape V A E H (assembly ys j xs)) (u : Slice j ys xs H τ T)
include g u

theorem tilt (p : Cube X) (q : Cube Y) (e : Y j.id≤X j.id)
    (hp : 0≤h) (near : Apart j.id X Y h) (l : 0≤r) (b : r≤4*j.a) :
    let d := X j.id-Y j.id
    let v := V X j.c r-V Y j.c r
    10000*d*bump j r-h*j.mass ≤ 50000*v ∧
    50000*v ≤ 100000*d*bump j r+h*j.mass := by
  have e1 := g.cleared u p l
  have e2 := g.cleared u q l
  have lip := u.localLip near hp l b
  have dn := g.denLo u.head.cp l
  have nd := g.denHi u l b
  have rp := mul_nonneg (show 0≤X j.id-Y j.id by grind) (bumpNN u.head.toValid l)
  have hk := mul_nonneg hp (le_of_lt u.head.mp)
  have := mul_le_mul_of_nonneg_left dn rp
  have := mul_le_mul_of_nonneg_left nd rp
  have := mul_le_mul_of_nonneg_left dn hk
  have d : 0<den E j.c r := by grind
  unfold θ at e1 e2
  constructor <;> apply (mul_le_mul_iff_of_pos_right d).mp <;> grind

theorem bounds : Bounds (fun X => V X j.c) T j := by
  refine ⟨fun _ p e _ => g.cold u p e,?_,fun _ p _ => g.outside u p,?_⟩
  · intro X p e r l b
    have := g.hot u p e
    have := g.startBound u p l b
    grind
  intro X Y p q e h hp near x y xl xw yl yu
  have dx := g.tilt u p q e hp near xl xw.2
  have dy := g.tilt u p q e hp near yl (by have := u.head.small; have := u.head.dp; grind)
  have dp : 0≤X j.id-Y j.id := by grind
  have := mul_le_mul_of_nonneg_left (bumpWindow u.head.toValid xl xw) dp
  have := mul_le_mul_of_nonneg_left (bumpCap u.head.toValid xl) dp
  have := mul_le_mul_of_nonneg_left (u.slopeSmall yl yu) dp
  have := mul_nonneg dp (bumpNN u.head.toValid yl)
  have := mul_nonneg dp (le_of_lt u.head.mp)
  have := mul_nonneg hp (le_of_lt u.head.mp)
  constructor
  · grind
  intro z; subst h; grind

end Shape
#print axioms Shape.bounds
end Switch.Design
