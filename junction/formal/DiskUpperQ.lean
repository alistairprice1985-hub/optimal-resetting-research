import DiskCauchyHigh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {U V P Q : Plane R} {L M q q' j j' g α : R} {m : Nat}

/-- In the plane of the squared variable, a radius t² circle
    around the point representing z² lies in the 90 t² disk.
    q and q' denote squared moduli of the function and its derivative. -/
structure ClearedChart (t L B q q' : R) : Prop where
  data : ∃ U V P Q, Chart0 (t^2) U V P Q ∧
    q = norm U V 0 0 ∧ q' = norm P Q 0 0 ∧
    q*L ≤ B ∧ ∀ i j, rad 0 i j = (t^2)^2 → norm U V i j*L ≤ B

theorem ClearedChart.est (h : ClearedChart t L B q q') (hc : CompleteUnit R)
    (ht : 0 < t) (p : 0 < L) (b : 0 ≤ B) :
    0 ≤ q ∧ 0 ≤ q' ∧ q*L ≤ B ∧ t^4*q'*L ≤ B := by
  obtain ⟨U,V,P,Q,e,rfl,rfl,v,z⟩ := h.data
  have k := weightedCauchy hc (square ht) e p b z
  exact ⟨normNN _ _ _ _,normNN _ _ _ _,v,by grind⟩

theorem bracket (ht : 0 < t)
    (h : 0 ≤ q ∧ 0 ≤ q' ∧ q*1 ≤ A ∧ t^4*q'*1 ≤ A)
    (k : 0 ≤ j ∧ 0 ≤ j' ∧ j*t^4 ≤ B ∧ t^4*j'*t^4 ≤ B)
    (e : M^2*g ≤ 2*Z^4*(q*j'+q'*j)) :
    t^8*M^2*g ≤ 4*Z^4*A*B := by
  have t4 := High.pow_nn (show 0 ≤ t by grind) 4
  have t8 := High.pow_nn (show 0 ≤ t by grind) 8
  have a := Count.product (mul_nonneg h.1 zero_le_one)
    (mul_nonneg (mul_nonneg t4 k.2.1) t4) h.2.2.1 k.2.2.2
  have b := Count.product (mul_nonneg (mul_nonneg t4 h.2.1) zero_le_one)
    (mul_nonneg k.1 t4) h.2.2.2 k.2.2.1
  have z : 0 ≤ Z^4 := by have := sq_nonneg (a:=Z^2); grind
  have := mul_le_mul_of_nonneg_left (show t^8*(q*j'+q'*j) ≤ 2*A*B by grind) z
  have := mul_le_mul_of_nonneg_left e t8
  grind

theorem envelope (h : 1 ≤ 4*α) (p : 0 < M)
    (e : t^8*M^2*g ≤ 4*Z^4*(90^m)^2*(2^64*36000*Z^2*90^m*M)^2) :
    t^8*g ≤ 2^(200+28*m)*Z^8*α := by
  have cost : ((90:R)^m)^4 ≤ 2^(28*m) := by
    rw [Moments.pow_mul_exp,Nat.mul_comm m 4,←Moments.pow_mul_exp,←Moments.pow_mul_exp]
    exact Moments.pow_le (by grind) (by grind) m
  have zp : 0 ≤ Z^8 := by have := sq_nonneg (a:=Z^4); grind
  have q := mul_nonneg (sq_nonneg (a:=M)) zp
  have c := mul_le_mul_of_nonneg_right cost q
  have b := High.pow_nn (show (0:R) ≤ 2 by grind) (28*m)
  have k := mul_le_mul_of_nonneg_left h (mul_nonneg b q)
  have := mul_nonneg b q
  apply (mul_le_mul_iff_of_pos_left (square p)).mp
  rw [Semiring.pow_add]
  grind

/-- q,j are the squared moduli of Q and QM at the squared argument.
    The last input is the triangle bound on the Wronskian. -/
def Clearing (Z t M g : R) (m : Nat) :=
  ∃ q q' j j', ClearedChart t 1 (((90:R)^m)^2) q q' ∧
    ClearedChart t (t^4) ((2^64*36000*Z^2*90^m*M)^2) j j' ∧
    M^2*g ≤ 2*Z^4*(q*j'+q'*j)

theorem Clearing.bound (h : Clearing Z t M g m) (hc : CompleteUnit R)
    (ht : 0 < t) (pm : 0 < M) (ha : 1 ≤ 4*α) :
    t^8*g ≤ 2^(200+28*m)*Z^8*α := by
  obtain ⟨q,q',j,j',v,w,k⟩ := h
  exact envelope ha pm (bracket ht (v.est hc ht zero_lt_one sq_nonneg)
    (w.est hc ht (Moments.power_pos ht 4) sq_nonneg) k)

#print axioms Clearing.bound

end DiskProof
