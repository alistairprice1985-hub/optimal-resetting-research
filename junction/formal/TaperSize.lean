import TaperMask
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

open Lattice
theorem Deck.row (b₀ : 0≤A) (l : Deck m A p) (i : Nat) : norm (p i)≤(m:R)*A := by
  by_cases k : i<m
  · have q:=natCast_le_natCast_of_le (R:=R) (i+1) m k
    rw [Semiring.natCast_succ] at q
    exact le_trans (l.2.bound i) (mul_le_mul_of_nonneg_right q b₀)
  rw [l.1 i (by omega),normPos (le_refl _)]
  exact mul_nonneg (cast_nn m) b₀

theorem covered (l : Deck (2*n) (64*z) p) (a : 0≤d) (b : d≤1) (u : 0<n) (h : 0<z) :
    Size (mask d p) (2*n+1) n (2*(384*z*(n:R)^2)) := by
  have k:=l.masked a b
  have x : 1≤(n:R) := by
    have := natCast_le_natCast_of_le (R:=R) 1 n u
    rw [Semiring.natCast_one] at this
    exact this
  have s : 0≤(n:R):=cast_nn n
  have v:=mul_pos h (show 0<(n:R) by grind)
  have v₂:=mul_pos v (show 0<(n:R) by grind)
  refine Size.ofUniform u (by grind) (Nat.le_refl _) k.1 ?_ ?_
  · intro j _
    have r:=k.row (by grind) j
    rw [Semiring.natCast_succ,Semiring.natCast_mul,show ((2:Nat):R)=2 by grind] at r
    have w:=normSides (mask d p j)
    have :=mul_le_mul_of_nonneg_left (le_trans w.2 r) s
    have :=mul_le_mul_of_nonneg_left (le_trans (show -mask d p j≤norm (mask d p j) by grind) r) s
    have :=mul_le_mul_of_nonneg_left x (le_of_lt v)
    grind
  intro j _
  have r:=k.2.diff j
  have w:=normSides (mask d p (j+1)-mask d p j)
  have :=mul_le_mul_of_nonneg_left (le_trans w.2 r) (sq_nonneg (a:=(n:R)))
  have :=mul_le_mul_of_nonneg_left (le_trans (show -(mask d p (j+1)-mask d p j)≤
    norm (mask d p (j+1)-mask d p j) by grind) r) (sq_nonneg (a:=(n:R)))
  grind

theorem Deck.costMax (b₀ : 0≤A) (l : Deck m A p) : cost p m≤(m:R)^2*A := by
  have j (k : Nat) : cost p k≤(k:R)*((m:R)*A) := by
    induction k with
    | zero => rw [cost,Semiring.natCast_zero];grind
    | succ k ih =>
      rw [Lattice.costStep,Semiring.natCast_succ]
      have := l.row b₀ k
      grind
  have := j m;grind

theorem Deck.readMax (b₀ : 0≤A) (l : Deck m A p) (d : norm y≤1) :
    norm (read p m y)≤(m:R)^2*A := by
  have h:=le_trans (size p m d) (l.costMax b₀)
  have q:= (coordinates (valP p m (real y))).1
  unfold read
  exact normOf (by grind) (by grind)
#print axioms covered

end Optical.Taper
