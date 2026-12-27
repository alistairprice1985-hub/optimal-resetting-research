import TaperClosed
import Taylor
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

open Correct Short.Taylor
theorem Book.power (p : Book S δ n f A) (i : Nat) : Book S δ n (fun y => f y^i) (A^i) := by
  induction i with
  | zero => simp only [Semiring.pow_zero];exact Book.const (by rw [normPos (by grind)];exact le_refl _)
  | succ i ih =>
    simp only [Semiring.pow_succ]
    exact ih.mul p

theorem Book.sum (h : Book S δ n f A) (j : ∀ i,0≤p i) (m : Nat) :
    Book S δ n (fun y => partialSum (term p (f y)) m) (partialSum (term p A) m) := by
  induction m with
  | zero => exact bookZero n
  | succ m ih =>
    have w := (h.power m).scale (p m)
    rw [normPos (j m)] at w
    exact ih.add w

theorem sumLim (p₀ : ∀ i,0≤p i) (h : High.Sum p x) :
    Lim (partialSum p) x := by
  intro d hd
  obtain ⟨t,q,e⟩ := Bridge.quarter hd
  obtain ⟨m,u⟩:=h.approx p₀ q
  refine ⟨m,?_⟩
  intro i k
  have := u i k;have := h.1 i
  unfold DiskProof.Close
  grind

theorem Book.series (hc : CompleteUnit R) (h : Book S δ n f A)
    (z : ∀ y,S y → 0≤f y) (j : ∀ i,0≤p i)
    (v : ∀ y,S y → High.Sum (term p (f y)) (g y))
    (u : ∀ m,partialSum (term p A) m≤B) : Book S δ n g B := by
  refine Book.closed hc (F₀:=fun i y => partialSum (term p (f y)) i)
    (fun i => (h.sum j i).mono (u i)) (fun _ => le_refl B) (Lim.const B) ?_
  intro y w
  exact sumLim (fun i => mul_nonneg (j i) (High.pow_nn (z _ w) i)) (v _ w)

theorem geometric (s : 0≤x) (u : 2*x≤1) (b : 0≤B) (v : ∀ i,p i≤B) (m : Nat) :
    partialSum (term p x) m≤2*B := by
  have w (j : Nat) : partialSum (term p x) j+2*B*x^j≤2*B := by
    induction j with
    | zero => rw [partialSum,Semiring.pow_zero];grind
    | succ j ih =>
      have nn:=High.pow_nn s j
      have := mul_le_mul_of_nonneg_right (v j) nn
      have := mul_le_mul_of_nonneg_left u (mul_nonneg b nn)
      rw [partialSum,Semiring.pow_succ]
      unfold term at *
      grind
  have := mul_nonneg b (High.pow_nn s m)
  have := w m
  grind

#print axioms Book.series

end Optical.Taper
