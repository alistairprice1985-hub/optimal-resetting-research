import GrowthWindow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}

namespace Growth
variable (w₀ : Growth n H s D d t h B)
include w₀

theorem depth : B*d^2=10^44*(n:R)^2 := by
  have := w₀.price; have := w₀.energy
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left w₀.tp).mp <;> grind

theorem broad : B*d^2≤B*d ∧ B*d≤B := by
  have q : d≤1 := by have := w₀.tiny; grind
  have p := mul_le_mul_of_nonneg_left q (le_of_lt w₀.bp)
  have r := mul_le_mul_of_nonneg_left q (le_of_lt (mul_pos w₀.bp w₀.dp))
  grind

theorem large : 1≤B ∧ 80≤B*d^2 ∧ 4*(n:R)^2≤B := by
  have := w₀.depth; have := w₀.broad; have := w₀.n_sq; have := w₀.big; grind

theorem fit (exp : Switch.BM.Exponential E) (size : E (2*s)≤(n:R)) :
    1≤B ∧ 4≤B*(E (-2*s))^2 ∧ 80≤B*d^2 ∧ 32*d≤1 := by
  refine ⟨w₀.large.1,?_,w₀.large.2.1,w₀.tiny⟩
  have z : E (2*s)*E (-2*s)=1 := by
    rw [←exp.add, show 2*s+ -2*s=0 by grind, exp.zero]
  have u := mulWeak (le_of_lt (exp.pos _)) (le_of_lt (exp.pos _)) size size
  have q : 4*(E (2*s))^2≤B := by have := w₀.large.2.2; grind
  have v := mul_le_mul_of_nonneg_right q (sq_nonneg (a:=E (-2*s)))
  rw [show 4*(E (2*s))^2*(E (-2*s))^2=4*(E (2*s)*E (-2*s))^2 by grind,z] at v
  exact le_trans (by grind) v

theorem cost : B*H^2=64*10^68*(n:R)^4 := by
  rw [←w₀.units]
  have := congrArg (fun x:R => x*(n:R)^2) w₀.depth; grind

theorem budget : 1024*B≤10^76*(n:R)^4/H^2 := by
  have v : 0<H^2 := power_pos (by have := w₀.low; grind) _
  rw [Field.div_eq_mul_inv]
  apply (mul_le_mul_iff_of_pos_right v).mp
  rw [Semiring.mul_assoc (10^76*(n:R)^4),Field.inv_mul_cancel (show H^2≠0 by grind)]
  have := w₀.cost; have := sq_nonneg (a:=(n:R)^2); grind

theorem limit (bp : 0<b) (sm : 2*b≤1) :
    ∃ L, b*L=10*B ∧ 1≤L ∧ 1+24*B^2/b≤L^2 ∧ 10000*(n:R)≤d*L ∧ 2≤d*L := by
  obtain ⟨L,eq⟩ : ∃ L, b*L=10*B := by
    refine ⟨b⁻¹*(10*B),?_⟩
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show b≠0 by grind), Semiring.one_mul]
  have lo : 10*B≤L := by
    apply (mul_le_mul_iff_of_pos_left bp).mp
    have := mul_le_mul_of_nonneg_right sm (le_of_lt w₀.bp); have := w₀.bp; grind
  have m := w₀.large.1
  have j : 10000*(n:R)≤d*L := by
    have := mul_le_mul_of_nonneg_left lo (le_of_lt w₀.dp)
    have := w₀.depth; have := w₀.broad; have := w₀.n_sq; have := w₀.big; grind
  refine ⟨L,eq,by grind,?_,j,by have := w₀.big; grind⟩
  rw [Field.div_eq_mul_inv]
  apply (mul_le_mul_iff_of_pos_right bp).mp
  rw [Semiring.right_distrib,Semiring.mul_assoc (24*B^2),Field.inv_mul_cancel (show b≠0 by grind)]
  have := mul_le_mul_of_nonneg_left lo (le_of_lt w₀.bp)
  have := mul_le_mul_of_nonneg_left m (le_of_lt w₀.bp)
  have := congrArg (fun x:R => x*L) eq
  grind

#print axioms limit
#print axioms fit
#print axioms budget
end Growth
end Optical.Taper
