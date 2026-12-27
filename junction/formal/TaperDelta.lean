import TaperIdeal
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

def poly (s v a h k : R) := s*h+v*k+a*h*k
def base (x s a : R) := s+(x-1)*a
def bottom (y x s a : R) := (x-1)*base x s a*(1+y)
def change (x s v a i h k : R) := poly s v a h k-poly s v a i (x-1)
def error (y x s v a i h k : R) := change x s v a i h k*(bottom y x s a)⁻¹

theorem bottomPos (l : -1<y) (m : 1<x) (b : 0<s) (c : 0≤a) : 0<bottom y x s a := by
  have j : 0<x-1 := by grind
  have := mul_nonneg (le_of_lt j) c
  exact mul_pos (mul_pos j (show 0<base x s a by unfold base;grind)) (by grind)

theorem errorEq (z : 0<bottom y x s a) (v i h k : R) :
    error y x s v a i h k*bottom y x s a=change x s v a i h k := by
  unfold error
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]

theorem polyMono {h' k' : R} (l : 0≤s) (r : 0≤v) (p : 0≤a)
    (i : 0≤h) (j : 0≤x) (u : h≤h') (w : x≤k') :
    poly s v a h x≤poly s v a h' k' := by
  have := mul_le_mul_of_nonneg_left (mulWeak i j u w) p
  have := mul_le_mul_of_nonneg_left u l
  have := mul_le_mul_of_nonneg_left w r
  unfold poly;grind

#print axioms errorEq

end Optical.Taper
