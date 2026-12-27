import VariationCross
import PrismOptima
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}
def ratio (X Y : Nat→R→R) (x : R) := X 0 x*(Y 0 x)⁻¹
def slope (X Y : Nat→R→R) (x : R) :=
  Y 1 x*(Y 0 x)⁻¹*(Y 0 x)⁻¹*osc X Y 0 x

theorem Smooth.slope (p : Smooth X Y) :
    D (ratio X Y) (Variation.slope X Y) := by
  apply ((p.num 0).mul (RI.reciprocalD (p.den 0) (p.pos 0))).eq
  intro t ht
  have h := Field.mul_inv_cancel (show Y 0 t≠0 by have := p.pos 0 t ht;grind)
  have k := Field.mul_inv_cancel (show Y 1 t≠0 by have := p.pos 1 t ht;grind)
  unfold Variation.slope osc
  grind

theorem Series.equal (h : Series a c b X Y) (o : Data a c b v A C B f)
    (p : Smooth X Y) (i : 0<x) : f x=ratio X Y x := by
  have l := p.pos 0 x (le_of_lt i)
  rw [ratio,h.base o i,Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.mul_one]

theorem weight (p : Smooth X Y) (l : 0<x) :
    0<Y 1 x*(Y 0 x)⁻¹*(Y 0 x)⁻¹ :=
  mul_pos (mul_pos (p.pos 1 _ (le_of_lt l)) (inv_pos_iff.mpr (p.pos _ _ (le_of_lt l))))
    (inv_pos_iff.mpr (p.pos _ _ (le_of_lt l)))

theorem atMin (p : Smooth X Y) (eq : ∀ z,0<z → f z=ratio X Y z)
    (l : 0<x) (h : Prism.LocalMinimum f x) : osc X Y 0 x=0 := by
  have s : slope X Y x=0 := h.zero l (Prism.derOf (Prism.der p.slope) eq (fun _ _=>rfl))
  have t := weight p l
  unfold slope at s
  have z := congrArg (fun y=>(Y 1 x*(Y 0 x)⁻¹*(Y 0 x)⁻¹)⁻¹*y) s
  have := Field.inv_mul_cancel (show Y 1 x*(Y 0 x)⁻¹*(Y 0 x)⁻¹≠0 by grind)
  grind

theorem exclude (hc : CompleteUnit R) (p : Smooth X Y) (q : Cross X Y 1)
    (eq : ∀ z,0<z → f z=ratio X Y z) (l : 0<x) (t : x<y)
    (hx : Prism.LocalMinimum f x) (hy : Prism.LocalMinimum f y) : False := by
  have h := atMin p eq l hx
  have j := atMin p eq (lt_trans l t) hy
  have a := (roots p hc q l t h j).1
  obtain ⟨u,v,z,w,mn⟩ := hx
  obtain ⟨d,dp,de,du⟩ := smaller l (show 0<x-u by grind)
  have g : 0<x-d := by grind
  have y₀ := mn (x-d) (by grind) (by grind) (by grind)
  rw [eq x l,eq _ g] at y₀
  have y₁ := p.slope.strict hc (le_of_lt g) (show x-d<x by grind) (by
    intro r i k
    have rp := lt_trans g i
    have b := p.negative hc 0 (le_of_lt rp) k
      (fun s j w => q.left w (lt_trans rp j) (le_of_lt a))
    rw [h] at b
    exact mul_pos (weight p rp) b)
  grind
end Variation
