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

theorem Book.id (h : ∀ y,S y → norm y≤1) (p : 0≤δ) : Book S δ n (fun y => y) (1+δ) := by
  have v : 0≤1+δ ∧ ∀ y,S y → norm y≤1+δ := ⟨by grind,fun y w => le_trans (h y w) (by grind)⟩
  cases n with
  | zero => exact v
  | succ n =>
    exact ⟨v,fun x w j => ⟨fun _ => 1,by intros;grind,Book.const (by rw [normPos (by grind)];grind)⟩⟩

theorem allocation (u : 0≤H) (p : 0≤d) (l : 0≤δ)
    (r : 4*δ*((n:R)+1)≤1) :
    d+(H+(n:R)*d)*(1+2*δ*(n:R)) ≤
       (1-δ)*((H+((n:R)+1)*d)*(1+2*δ*((n:R)+1))) := by
  have h : 0≤(n:R) := by grind
  have := mul_nonneg h p
  have := mul_nonneg l h
  have a : 0≤H+(n:R)*d := by grind
  have := mul_le_mul_of_nonneg_left r (mul_nonneg l a)
  have := mul_le_mul_of_nonneg_left r (mul_nonneg l p)
  have := mul_nonneg l p
  have := mul_nonneg l a
  have := mul_nonneg (mul_nonneg l h) p
  grind

end Optical.Taper
