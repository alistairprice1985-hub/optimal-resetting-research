import RippleRoute
import RippleLoadBounds

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

open Robust

theorem scaledPrice (x : ξ*ρ=B*H) (y : ξ*σ=B*J) (z : r*ρ=ξ*H) :
    ξ*bill r P S V W ρ σ=ξ*P+B*(S*H+V*J+W*ξ*(H*J)) := by
  have e := congrArg (fun t => S*t) x
  have f := congrArg (fun t => V*t) y
  have g := congrArg (fun t => W*ξ*H*t) y
  unfold bill;rw [z];grind

theorem wallBill (l : Bounds b c r P S V W) (h : 0<ξ) (a : 0<α) (j : 0<B)
    (x : ξ*ρ=B*H) (y : ξ*σ=B*J) (z : r*ρ=ξ*H)
    (m : 4*(b*ξ)*t≤1) (p : Safe (b*ξ) α t H) (q : Safe (b*ξ) α t J) :
    (1-2*α)*(B*b*c)≤bill r P S V W ρ σ := by
  have i := l.left
  have k := lt_of_lt_of_le i l.middle
  have v := l.unit
  have o := protect (mul_pos i h) a m p q
  have d : (b*ξ)*(1-2*α)*c≤S*H+V*J+W*ξ*(H*J) := by
    have := mul_le_mul_of_nonneg_right o (le_of_lt k)
    have := mul_le_mul_of_nonneg_right (show c≤S by have := l.path;grind) (le_of_lt p.1)
    have := mul_le_mul_of_nonneg_right l.bend (le_of_lt q.1)
    have := mul_le_mul_of_nonneg_right l.cross (le_of_lt (mul_pos h (mul_pos p.1 q.1)))
    grind
  apply (mul_le_mul_iff_of_pos_left h).mp
  rw [scaledPrice x y z]
  have := mul_le_mul_of_nonneg_left d (le_of_lt j)
  have := mul_nonneg (le_of_lt h) l.origin
  grind

theorem dipBill (l : Bounds b c r P S V W) (w : W≤(1+6*r)*(b*c))
    (h : 0<ξ) (a : 0<α) (i₀ : 1024*α≤1) (j : 2≤B)
    (x : ξ*ρ=B*H) (y : ξ*σ=B*J) (z : r*ρ=ξ*H)
    (p : 0<H) (p' : H≤1-120*α) (q : 0<J) (q' : J≤1-120*α)
    (e : ξ^2=B*r) (g : 1≤α*(b*ξ)) (r₀ : 0<r) (r₁ : r≤α) :
    bill r P S V W ρ σ < (1-4*α)*(B*b*c) := by
  have i := l.left
  have k := lt_of_lt_of_le i l.middle
  have t := l.unit
  have t' := l.middle
  have c₀ : 1≤2*c := by grind
  obtain ⟨P₁,S₁,V₁,_⟩ := l.low r₀ (by grind)
  have v : S*H+V*J+W*ξ*(H*J)≤4+b*c*ξ*(1-114*α) := by
    have := mul_le_mul_of_nonneg_right S₁ (le_of_lt p)
    have := mul_le_mul_of_nonneg_right V₁ (le_of_lt q)
    have := mul_le_mul_of_nonneg_right w (le_of_lt (mul_pos h (mul_pos p q)))
    have u : (1+6*r)*(H*J)≤1-114*α := by
      have := product (le_of_lt p) (le_of_lt q) p' (show J≤1 by grind)
      have := mul_le_mul_of_nonneg_left (show H*J≤1 by grind) (le_of_lt r₀)
      grind
    have := mul_le_mul_of_nonneg_left u (le_of_lt (mul_pos (mul_pos i k) h))
    grind
  have b₀ : 0<B := by grind
  have f : ξ≤B := by
    have := mul_le_mul_of_nonneg_left (show r≤B by grind) (le_of_lt b₀)
    apply Bridge.sq_le (le_of_lt b₀);grind
  have o : 1≤2*(b*c*ξ*α) := by have := mul_le_mul_of_nonneg_left g (le_of_lt k);grind
  apply (mul_lt_mul_iff_of_pos_left h).mp
  rw [scaledPrice x y z]
  have := mul_le_mul_of_nonneg_left o (le_of_lt b₀)
  have := mul_le_mul_of_nonneg_left v (le_of_lt b₀)
  have := mul_le_mul_of_nonneg_left P₁ (le_of_lt h)
  grind

end Ripple

