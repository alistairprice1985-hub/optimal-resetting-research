import ProfileMoving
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



theorem variation {u v w : R} (l : Inside X t) (p : 0≤d)
    (i : -d≤a-u ∧ a-u≤d) (j : -d≤b-v ∧ b-v≤d) (k : -d≤c-w ∧ c-w≤d) :
    -((1+2*X+X^2)*d)≤reciprocal a b c t-reciprocal u v w t ∧
    reciprocal a b c t-reciprocal u v w t≤(1+2*X+X^2)*d := by
  have hx := le_trans l.1 l.2
  have z := Scalar.mulBound p hx i.1 i.2 (show -X≤t by have := l.1; grind) l.2
  have y := Scalar.mulBound p (sq_nonneg (a:=X)) k.1 k.2
    (show -(X^2)≤t^2 by have := sq_nonneg (a:=t); have := sq_nonneg (a:=X); grind)
    (powWeak l.1 l.2 2)
  unfold reciprocal
  grind

theorem diffBound (i : 0<a⁻¹ ∧ a⁻¹≤4) (j : 0<b⁻¹ ∧ b⁻¹≤4)
    (p : 0≤d) (q : 0≤B) (l : -d≤a-b ∧ a-b≤d) :
    -(128*B*d)≤B*(a⁻¹*a⁻¹)-B*(b⁻¹*b⁻¹) ∧ B*(a⁻¹*a⁻¹)-B*(b⁻¹*b⁻¹)≤128*B*d := by
  have h := Scalar.mulBound p (show (0:R)≤4 by grind) l.1 l.2 (show -4≤a⁻¹ by grind) i.2
  have u := Scalar.mulBound (show 0≤d*4 by grind) (show (0:R)≤4 by grind) h.1 h.2
    (show -4≤b⁻¹ by grind) j.2
  have z : (a-b)*a⁻¹*b⁻¹=b⁻¹-a⁻¹ := by
    have := Field.mul_inv_cancel (a:=a) (by have := inv_pos_iff.mp i.1; grind)
    have := Field.mul_inv_cancel (a:=b) (by have := inv_pos_iff.mp j.1; grind)
    grind
  rw [z] at u
  have t := Scalar.mulBound (show 0≤d*4*4 by grind) (show (0:R)≤8 by grind) u.1 u.2
    (show -8≤b⁻¹+a⁻¹ by grind) (show b⁻¹+a⁻¹≤8 by grind)
  have := mul_le_mul_of_nonneg_left t.1 q
  have := mul_le_mul_of_nonneg_left t.2 q
  grind

theorem quadratic (hx : 0<X) (g : 0<B)
    (a' : Scalar n A a₁) (b' : Scalar n A b₁) (c' : Scalar n A c₁)
    (l : ∀ p, A p → Inside X (T p))
    (r : ∀ p, A p → ∀ t, Inside (T p) t →
      0<(reciprocal (a₁ p) (b₁ p) (c₁ p) t)⁻¹ ∧ (reciprocal (a₁ p) (b₁ p) (c₁ p) t)⁻¹≤4) :
    OnOverlap n A T (fun p t =>
      B*((reciprocal (a₁ p) (b₁ p) (c₁ p) t)⁻¹*(reciprocal (a₁ p) (b₁ p) (c₁ p) t)⁻¹)) := by
  intro p hp e ep
  have zp : 0<1+2*X+X^2 := by have := sq_nonneg (a:=X); grind
  have sp := mul_pos (show 0<128*B by grind) zp
  have cp := mul_pos (inv_pos_iff.mpr sp) ep
  obtain ⟨d,h,u⟩ := a'.pair b' hp cp
  obtain ⟨w,i,v⟩ := c' p hp _ cp
  obtain ⟨δ,t,y,z⟩ := smaller h i
  refine ⟨δ,t,?_⟩
  intro q hq j x lp lq
  obtain ⟨k,m⟩ := u q hq (j.mono (le_of_lt y))
  have o := v q hq (j.mono (le_of_lt z))
  have D := variation (show Inside X x from ⟨lp.1,le_trans lp.2 (l p hp).2⟩) (le_of_lt cp) k m o
  have C := diffBound (r p hp x lp) (r q hq x lq) (le_of_lt (mul_pos zp cp)) (le_of_lt g) D
  rw [←Semiring.mul_assoc,←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul] at C
  exact C
end Cells
end Optical

