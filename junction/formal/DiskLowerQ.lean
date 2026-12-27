import DiskLink
import HighPole
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {μ p' u : Nat → R} {m : Nat} {F G : Plane R}

theorem distance (ht : 0 < t) (h : 16*rad t x y ≤ t^2)
    (p : 0 < a) (nn : 0 ≤ b)
    (e : b^2 = (a+x^2-y^2)^2+(2*x*y)^2) :
    a ≤ b ∧ t^2 ≤ 4*b := by
  have d := square ht
  have j := sq_nonneg (a:=4*(x-t)+t)
  have l := sq_nonneg (a:=x-t)
  have v := sq_nonneg (a:=y)
  unfold rad at h
  have s : 3*t ≤ 4*x := (mul_le_mul_iff_of_pos_left ht).mp (by grind)
  have := Count.product (show 0 ≤ 3*t by grind) (show 0 ≤ 3*t by grind) s s
  have := sq_nonneg (a:=2*x*y)
  have k : a+x^2-y^2 ≤ b := by
    by_cases z : b < a+x^2-y^2
    · have := mul_pos (show 0 < a+x^2-y^2-b by grind) (show 0 < a+x^2-y^2+b by grind)
      grind
    grind
  grind

structure Comparison (F G : Plane R) (x y t : R) (m : Nat) : Prop where
  nn : 0 ≤ F x y
  data : ∃ μ u p, (∀ i, 0 < μ i) ∧ High.Normalized μ u p (t^2) ∧
    (∀ i, (u i)^2 = (μ i+x^2-y^2)^2+(2*x*y)^2) ∧
    G x y = (Count.prod p m)^4 * F x y

theorem Comparison.bound (h : Comparison F G x y t m) (ht : 0 < t)
    (r : 16*rad t x y ≤ t^2) : F x y ≤ 2^(12*m)*G x y := by
  obtain ⟨μ,u,p,k,n,e,g⟩ := h.data
  have b := High.lowerQ k (square ht) n
    (fun i => distance ht r (k i) (n i).1 (e i)) m
  have l := powWeak (show (0:R) ≤ 1 by grind) b 4
  rw [Semiring.one_pow,Moments.pow_mul_base,Moments.pow_mul_exp] at l
  have q := Moments.pow_le (show (0:R)<5^4 by grind)
    (show (5:R)^4 ≤ 2^12 by grind) m
  rw [Moments.pow_mul_exp,Moments.pow_mul_exp,Nat.mul_comm 4 m] at q
  have t1 := mul_le_mul_of_nonneg_right q (High.pow_nn (a:=(Count.prod p m)^2)
    sq_nonneg 2)
  have z : 1 ≤ 2^(12*m)*(Count.prod p m)^4 := by grind
  have := mul_le_mul_of_nonneg_right z h.nn
  rw [g]; grind

#print axioms Comparison.bound

end DiskProof
