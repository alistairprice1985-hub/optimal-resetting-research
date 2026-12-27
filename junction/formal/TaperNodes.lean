import TaperCoeff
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

def chain (τ : Nat → R) : Nat → R → R
  | 0, _ => 1
  | m+1,y => (y-τ 0)*chain (drop τ) m y

structure Nodes (S : R → Prop) (δ : R) (τ : Nat → R) (n : Nat) : Prop where
  left : 0≤δ
  small : 4*δ*(n:R)≤1
  inside : ∀ i,i<n → S (τ i) ∧ norm (τ i)≤δ

theorem Nodes.head (h : Nodes S δ τ (m+1)) :
    S (τ 0) ∧ norm (τ 0)≤δ := h.inside _ (Nat.zero_lt_succ _)
theorem Nodes.quarter (h : Nodes S δ τ (m+1)) : 4*δ≤1 := by
  have v:=h.small
  rw [Semiring.natCast_succ] at v
  have := mul_nonneg h.left (cast_nn (R:=R) m)
  grind
theorem Nodes.tail (h : Nodes S δ τ (m+1)) : Nodes S δ (drop τ) m := by
  have v:=h.small
  rw [Semiring.natCast_succ] at v
  have := h.left
  exact ⟨h.left,by grind,fun i k => h.inside _ (Nat.succ_lt_succ k)⟩

theorem peel (p : (1-x)*u=B+z) (q : (1-x)*v=C+u) (h : a=z+(y-x)*b) :
    a+B+(1-y)*C=(1-y)^2*v+(y-x)*(b+u+(1-y)*v) := by grind

theorem combine (p : (1-x)*u=B+z) (q : (1-x)*v=C+u) (h : a=z+(y-x)*b)
    (k : b+u+(1-y)*v=(1-y)^2*D+E*X) :
    a+B+(1-y)*C=(1-y)^2*(v+(y-x)*D)+((y-x)*E)*X := by
  rw [peel p q h,k];grind

theorem Edge.propagate (d : 0≤δ) (h : 4*δ*((m:R)+1)≤1) (a : norm x≤δ)
    (j : norm ((1-x)*c-b)≤8) (g : Edge p c (16+32*δ*(m:R))) :
    Edge (cons c x p) b (16+32*δ*((m:R)+1)) := by
  have k:= mul_nonneg d (cast_nn (R:=R) m)
  apply (g.push (le_trans j (by grind)) a).loose
  have := mul_le_mul_of_nonneg_left h d
  have := sq_nonneg (a:=δ)
  grind

end Optical.Taper
