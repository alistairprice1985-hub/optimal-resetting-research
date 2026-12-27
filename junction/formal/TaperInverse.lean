import TaperRing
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

theorem Book.recip (p : Book S δ n f A) (b : 0≤B) (h : 1+A*B≤B) :
    Book S δ n (fun y => (1+f y)⁻¹) B := by
  have a0:=p.nn
  have bp : 0<B := by have := mul_nonneg a0 b;grind
  have s : A<1 := (mul_lt_mul_iff_of_pos_right bp).mp (by grind)
  have e (y : R) (w : S y) :
      0<(1+f y)⁻¹ ∧ (1+f y)*(1+f y)⁻¹=1 ∧ norm ((1+f y)⁻¹)≤B := by
    have := p.bound w
    have g : 0<1+f y := by grind
    have l := inv_pos_iff.mpr g
    have j:=Field.mul_inv_cancel (show 1+f y≠0 by grind)
    refine ⟨l,j,?_⟩
    rw [normPos (le_of_lt l)]
    apply (mul_le_mul_iff_of_pos_left g).mp
    have := mul_le_mul_of_nonneg_right (p.bound w).1 b
    grind
  induction n with
  | zero => exact ⟨b,fun y w => (e y w).2.2⟩
  | succ n ih =>
    refine ⟨⟨b,fun y w => (e y w).2.2⟩,?_⟩
    intro x hx i
    obtain ⟨u,k,j⟩:=p.2 x hx i
    have m := (j.mul (ih p.less)).scale (-(1+f x)⁻¹)
    refine ⟨_,?_,m.mono ?_⟩
    · intro y w
      have := k y w
      have := (e x hx).2.1
      have := (e y w).2.1
      grind
    rw [minus,normPos (le_of_lt (e x hx).1)]
    have r:=normSides (f x)
    have t := mul_le_mul_of_nonneg_left h (le_of_lt (e x hx).1)
    have j:=mul_le_mul_of_nonneg_right r.1 (mul_nonneg (le_of_lt (e x hx).1) b)
    have eq:= congrArg (fun r => r*B) (e x hx).2.1
    clear p ih k m e
    grind

end Optical.Taper
