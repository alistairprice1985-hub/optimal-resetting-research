import TaperWindow
import TaperWeak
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

def skew (d y : R) := d*lessY y*(plusY y)⁻¹
def eta (d y : R) := d^2*((lessY y)^2*(plusY y)⁻¹)
def theta (d y : R) := d^3*((lessY y)^3*((plusY y)⁻¹)^2)
variable (w₀ : Window S δ n D d t h)
namespace Window
include w₀

theorem tinySq : 9*d^2≤1 := by
  have := mul_le_mul_of_nonneg_left w₀.tiny (le_of_lt w₀.left)
  have := w₀.tilt
  have := w₀.cap
  grind

theorem rateBound : Book S δ n (rate t d) h := by
  obtain ⟨u,v⟩:=w₀.simple
  have p := (v.power 2).shrink (zero_le_one (R:=R)) (by have := w₀.tinySq;grind) (sq_nonneg (a:=d))
  have q := ((u.power 2).sub p).mul (w₀.divs.2.power 2)
  have z := q.shrink (le_of_lt w₀.hn) (by
    have := w₀.frequency
    have := mul_nonneg (le_of_lt w₀.price) (sq_nonneg (a:=D))
    grind) (le_of_lt w₀.price)
  exact z.congr (by intro y _;unfold rate;grind)

theorem tilted : Book S δ n (fun y => skew d y * rate t d y) h := by
  obtain ⟨u,v⟩:=w₀.simple
  obtain ⟨i,j⟩:=w₀.divs
  have p := ((u.mul j).sub ((v.mul i).scale (d^2))).scale (t*d)
  have dp := le_of_lt w₀.left
  have tp := le_of_lt w₀.price
  have dk : 0≤D := by have := w₀.size;grind
  rw [normPos (mul_nonneg tp dp),normPos (sq_nonneg (a:=d))] at p
  have k : d^2*D≤D := by
    have := mul_le_mul_of_nonneg_right (show d^2≤1 by have :=w₀.tinySq;grind) dk
    grind
  have b : t*d*(3*D+d^2*(3*D))≤h := by
    have := mul_le_mul_of_nonneg_left (show 3*D+d^2*(3*D)≤6*D by grind) (mul_nonneg tp dp)
    have := mul_le_mul_of_nonneg_left (show d≤D by have := w₀.tiny;have := w₀.size;grind)
      (mul_nonneg tp dk)
    have := mul_nonneg tp (sq_nonneg (a:=D))
    have := w₀.frequency
    grind
  apply (p.mono b).congr
  intro y w
  have r:=Field.mul_inv_cancel (show plusY y≠0 by have :=w₀.side w;grind)
  have s:=Field.mul_inv_cancel (show lessY y≠0 by have :=w₀.side w;grind)
  unfold skew rate
  grind

theorem caps : Book S δ n (eta d) (9*h) ∧ Book S δ n (theta d) (27*h) ∧
    Book S δ n (fun y => d*lessY y) (3*h) := by
  have p:=w₀.simple.2
  have q:=w₀.divs.1
  have j:=w₀.hn
  refine ⟨((p.power 2).mul q).shrink (by grind) (by have := w₀.tail;grind) sq_nonneg,
    ((p.power 3).mul (q.power 2)).shrink (by grind) (by have := w₀.rare;grind)
      (High.pow_nn (le_of_lt w₀.left) 3),
    p.shrink (by grind) (by have := w₀.tilt;grind) (le_of_lt w₀.left)⟩
end Window

end Optical.Taper
