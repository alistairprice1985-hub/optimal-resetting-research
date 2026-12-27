import TaperLinear
import TaperInverse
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

def plusY (y : R) := 1+y
def lessY (y : R) := 1-y
def rate (t d y : R) := t*((plusY y)^2-d^2*(lessY y)^2)*(lessY y)⁻¹^2

/-- S is the range of real rates written in the interpolation coordinate.
    D controls both geometric series. t=1/(B d²). -/
structure Window (S : R → Prop) (δ : R) (n : Nat) (D d t h : R) : Prop where
  small : 4*δ*(n:R)≤1
  radius : 0≤δ
  width : δ≤1
  left : 0<d
  tiny : d≤1
  price : 0<t
  hn : 0<h
  cap : 100000000*h≤1
  size : 1≤D
  frequency : 16*t*D^2≤h
  tilt : d≤h
  tail : d^2*D≤h
  rare : d^3*D^2≤h
  real : ∀ y,S y → -1<y ∧ y<1 ∧ d*lessY y≤plusY y
  right : ∀ y,S y → 2*((lessY y)⁻¹+(n:R))≤D
  flip : ∀ y,S y → 2*((plusY y)⁻¹+(n:R))≤D
  ample : 2*(n:R)≤D

variable (w₀ : Window S δ n D d t h)
namespace Window
include w₀
theorem side (w : S y) : 0<plusY y ∧ 0<lessY y := by
  have := w₀.real _ w
  unfold plusY lessY;grind

theorem nn (w : S y) : 0≤rate t d y := by
  have j:=w₀.side w
  have k:=(w₀.real _ w).2.2
  have u:=mul_nonneg (le_of_lt w₀.left) (le_of_lt j.2)
  have v:=mulWeak u u k k
  exact mul_nonneg (mul_nonneg (le_of_lt w₀.price) (by grind)) sq_nonneg

theorem simple : Book S δ n plusY 3 ∧ Book S δ n lessY 3 := by
  have b : Book S δ n (fun _ => (1:R)) 1 := Book.const (by rw [normPos (by grind)]; exact le_refl _)
  have j : Book S δ n (fun y => y) (1+δ) := Book.id (by
    intro y w
    have := w₀.real _ w
    exact normOf (by grind) (by grind)) w₀.radius
  have := w₀.width
  exact ⟨(b.add j).mono (by grind),(b.sub j).mono (by grind)⟩

theorem divs : Book S δ n (fun y => (plusY y)⁻¹) D ∧
    Book S δ n (fun y => (lessY y)⁻¹) D := by
  let L := D/2-(n:R)
  have e : 2*(L+(n:R)*1)=D := by
    unfold L;rw [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
    grind
  have z : 0≤L := by have := w₀.ample;grind
  have p : norm (1:R)≤1 := by rw [normPos (by grind)];exact le_refl _
  have q : norm (-1:R)≤1 := by rw [minus];exact p
  constructor
  · refine (bookPole (le_refl 1) p zero_le_one z w₀.radius w₀.small ?_ ?_ ?_).mono (by grind)
    · intro y w;have := w₀.real _ w;grind
    · intro y w;rw [Semiring.one_mul]
      exact Field.mul_inv_cancel (show plusY y≠0 by have := w₀.side w;grind)
    intro y w
    rw [normPos (le_of_lt (inv_pos_iff.mpr (w₀.side w).1))]
    have := w₀.flip _ w;grind
  refine (bookPole (le_refl 1) q zero_le_one z w₀.radius w₀.small ?_ ?_ ?_).mono (by grind)
  · intro y w;have := w₀.real _ w;grind
  · intro y w
    rw [show 1+ -1*y=lessY y by unfold lessY;grind]
    exact Field.mul_inv_cancel (show lessY y≠0 by have := w₀.side w;grind)
  intro y w
  rw [normPos (le_of_lt (inv_pos_iff.mpr (w₀.side w).2))]
  have := w₀.right _ w;grind
end Window

end Optical.Taper
