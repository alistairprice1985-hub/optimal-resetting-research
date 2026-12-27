import TaperPole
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

theorem poleBudget (hu : 1≤α) (hv : norm β≤1) (p : 0≤d) (u : 0≤H)
    (l : 0≤δ) (c : 4*δ*(n:R)≤1) (r : ∀ y,S y → 0<α+β*y)
    (e : ∀ y,S y → (α+β*y)*f y=d) (h : ∀ y,S y → norm (f y)≤H) :
    Book S δ n f ((H+(n:R)*d)*(1+2*δ*(n:R))) := by
  induction n with
  | zero =>
    rw [Semiring.natCast_zero,show (H+0*d)*(1+2*δ*0)=H by grind]
    exact ⟨u,h⟩
  | succ n ih =>
    rw [Semiring.natCast_succ] at c ⊢
    have nn : 0≤(n:R)+1 := by grind
    have a := mul_nonneg nn p
    have b := mul_nonneg l nn
    have i : H≤(H+((n:R)+1)*d)*(1+2*δ*((n:R)+1)) := by
      have := mul_nonneg (show 0≤H+((n:R)+1)*d by grind) b
      grind
    refine ⟨⟨le_trans u i,fun _ w => le_trans (h _ w) i⟩,?_⟩
    intro x w j
    have g := r x w
    have ff := e x w
    have fx : 0≤f x := (mul_le_mul_iff_of_pos_left g).mp (by grind)
    have lq := Field.mul_inv_cancel (show α+β*x≠0 by grind)
    have eq : ∀ y,S y → f y=f x+(y-x)*((-β*(α+β*x)⁻¹)*f y) := by
      intro y z
      have := e y z
      have h : (α+β*x)*f y = (α+β*x)*(f x+(y-x)*((-β*(α+β*x)⁻¹)*f y)) := by grind
      exact le_antisymm ((mul_le_mul_iff_of_pos_left g).mp (by grind))
        ((mul_le_mul_iff_of_pos_left g).mp (by grind))
    refine ⟨_,eq,((ih (by grind)).scale _).mono ?_⟩
    rw [normPos fx,normMul,minus,normPos (le_of_lt (inv_pos_iff.mpr g))]
    apply (mul_le_mul_iff_of_pos_left g).mp
    have k := mulWeak (normNN β) (normNN x) hv j
    rw [←normMul] at k
    have := normSides (β*x)
    have cap:=allocation u p l c
    have low := mul_le_mul_of_nonneg_right (show 1-δ≤α+β*x by grind) (le_trans u i)
    let M := (H+(n:R)*d)*(1+2*δ*(n:R))
    have z := (ih (by grind)).nn
    have sm:=mul_le_mul_of_nonneg_right hv z
    have g1 : (α+β*x)*(norm β*(α+β*x)⁻¹*M)=norm β*M := by grind
    rw [g1]
    unfold M;grind

theorem bookPole (hu : 1≤α) (hv : norm β≤1) (p : 0≤d) (u : 0≤H)
    (l : 0≤δ) (c : 4*δ*(n:R)≤1) (r : ∀ y,S y → 0<α+β*y)
    (e : ∀ y,S y → (α+β*y)*f y=d) (h : ∀ y,S y → norm (f y)≤H) :
    Book S δ n f (2*(H+(n:R)*d)) := by
  apply (poleBudget hu hv p u l c r e h).mono
  have aa : 0≤(n:R) := by grind
  have := mul_nonneg aa p
  have := mul_le_mul_of_nonneg_left (show 1+2*δ*(n:R)≤2 by grind)
    (show 0≤H+(n:R)*d by grind)
  grind

end Optical.Taper
