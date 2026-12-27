import ProfileDesign
import ProfileQuadratic
import OpticJoinFinal
import BernMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y K : R} {n k j i m : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Brouwer

namespace Cells
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
  {F : (Nat → R) → Stage R} {a₁ b₁ c₁ T U₁ : (Nat → R) → R}
  {f g : R → R} {V₁ : (Nat → R) → R → R}


structure Good (J : Tile R) : Prop where
  len : 0≤J.len
  reg : Reg J.len J.σ
  bound : ∀ t, Inside J.len t → 0<J.σ t ∧ J.σ t≤4

def weight (B : R) (J : Tile R) (t : R) := B*(J.σ t*J.σ t)

theorem Good.regular {J : Tile R} (g : Good J) (B : R) :
    Reg J.len (weight B J) := (g.reg.mul g.reg).scale B

theorem Good.speed {J : Tile R} (g : Good J) (h : 0<B) (l : Inside J.len x) :
    -(16*B)≤weight B J x ∧ weight B J x≤16*B := by
  have v := g.bound x l
  have := mul_le_mul_of_nonneg_left (powWeak (le_of_lt v.1) v.2 2) (le_of_lt h)
  have := mul_nonneg (le_of_lt h) (sq_nonneg (a:=J.σ x))
  unfold weight; grind

theorem lengthScalar (a' : Scalar n A a₁) (b' : Scalar n A b₁)
    (ha : ∀ p, A p → 0<a₁ p) (hb : ∀ p, A p → 0<1+b₁ p)
    (ht : ∀ p, A p → 0<1+t*b₁ p) :
    Scalar n A (fun p => (design (a₁ p) (b₁ p) t).len) := by
  have g := (((Scalar.const 2).mul a').mul ((Scalar.const 1).add b')).mul
    ((Scalar.const 1).add ((Scalar.const t).mul b'))
  refine (Scalar.const (t-1)).mul (g.inv ?_)
  intro p i
  have u := mul_pos (mul_pos (show 0<2*a₁ p by have := ha p i; grind) (hb p i)) (ht p i)
  intro j; rw [j] at u; grind

theorem headScalar (hc : CompleteUnit R) (hx : 0<X) (g : 0<B)
    (a' : Scalar n A a₁) (b' : Scalar n A b₁)
    (ha : ∀ p, A p → 0<a₁ p) (hb : ∀ p, A p → 0<1+b₁ p)
    (z : ∀ p, A p → Good (design (a₁ p) (b₁ p) t))
    (s : Scalar n A T) (l : ∀ p, A p → Inside X (T p))
    (r : ∀ p, A p → T p≤(design (a₁ p) (b₁ p) t).len) :
    Scalar n A (fun p => I (weight B (design (a₁ p) (b₁ p) t)) (T p)) := by
  have v := (Scalar.const 1).add b'
  have u := ((Scalar.const 1).sub b').mul (v.inv (by
    intro p i; have := hb p i; grind))
  have w := (a'.mul (v.pow 2)).inv (by
    intro p i
    have j := mul_pos (ha p i) (square (hb p i))
    intro h; rw [h] at j; grind)
  have q := ((Scalar.const (-4)).mul a').mul b'
  apply moving hc hx (show 0≤16*B by grind) s l
    (fun p i => ((z p i).regular B).restrict (r p i))
    (fun p i _ k => (z p i).speed g ⟨k.1,le_trans k.2 (r p i)⟩)
  exact quadratic hx g u w q l (fun p i x k => (z p i).bound x ⟨k.1,le_trans k.2 (r p i)⟩)
end Cells
end Optical

