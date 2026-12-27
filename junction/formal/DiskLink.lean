import DiskAnchor
import DiskSmall
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F G : Plane R} {C : R} {u : Nat → R} {m i : Nat}

theorem unweight (ht : 0 < t) (h : 4*t ≤ Z) (tan : Tangent F Z C)
    (small : 16*rad t x y ≤ t^2) (dist : rad 0 x y ≤ 2*t^2)
    (lo : tilt F Z C Z 0 < tilt F Z C x y*2^n) :
    F Z 0 < F x y*2^n := by
  have hz : 0 < Z := by grind
  have s := sq_nonneg (a:=x-t)
  have v := sq_nonneg (a:=y)
  have j := sq_nonneg (a:=4*(x-t)+t)
  have b : 3*t ≤ 4*x := (mul_le_mul_iff_of_pos_left ht).mp (by unfold rad at small; grind)
  have px : 0 < x := by grind
  have t1 := mul_le_mul_of_nonneg_left h (show 0 ≤ t by grind)
  have t2 := mul_le_mul_of_nonneg_right b (show 0 ≤ Z by grind)
  have v1 := square ht
  have e : rad Z x y ≤ Z^2 := by unfold rad at *; grind
  have v2 := Count.product (show 0 ≤ 4*t by grind) (show 0 ≤ 4*t by grind) h h
  have d : rad 0 x y ≤ Z^2 := by grind
  have f := mul_le_mul_of_nonneg_left (powWeak (radNN _ _ _) d 13) (tan.nn x y px)
  have w := mul_le_mul_of_nonneg_right f (High.pow_nn (show (0:R) ≤ 2 by grind) n)
  rw [tan.tilt_center hz,tan.tilt_eq hz px e] at lo
  unfold weighted at lo
  apply (mul_lt_mul_iff_of_pos_right (Moments.power_pos hz 26)).mp
  grind

theorem anchorTransfer (fp : 0 < a) (low : a < b*2^n) (cmp : b ≤ 2^m*c) :
    0 < c ∧ a ≤ 2^(n+m)*c := by
  have := mul_le_mul_of_nonneg_right cmp (High.pow_nn (show (0:R) ≤ 2 by grind) n)
  have p := Moments.power_pos (show (0:R) < 2 by grind) (n+m)
  rw [Semiring.pow_add] at p ⊢
  exact ⟨(mul_lt_mul_iff_of_pos_left p).mp (by grind),by grind⟩

theorem powLinear (n : Nat) : (n:R)+1 ≤ (2:R)^n := by
  induction n with
  | zero => rw [Semiring.natCast_zero,Semiring.pow_zero]; grind
  | succ n ih =>
    have := Moments.cast_nn (R:=R) n
    rw [Semiring.natCast_succ,Semiring.pow_succ]; grind

theorem edgeTransfer (ht : 0 < t) (h : 4*t ≤ Z) (kZ : Z < (k:R)*t)
    (fp : 0 < a) (low : a ≤ 2^n*b)
    (up : t^8*c ≤ 2^m*Z^8*a) : c ≤ 2^(m+8*k+n)*b := by
  have hz : 0 < Z := by grind
  have p := mul_le_mul_of_nonneg_right (powLinear (R:=R) k) (show 0 ≤ t by grind)
  have q := powWeak (show 0 ≤ Z by grind) (show Z ≤ 2^k*t by grind) 8
  have s := Count.product (High.pow_nn (show 0 ≤ Z by grind) 8)
    (show 0 ≤ a by grind) q low
  have w := mul_le_mul_of_nonneg_left s (High.pow_nn (show (0:R) ≤ 2 by grind) m)
  rw [Moments.pow_mul_base,Moments.pow_mul_exp,Nat.mul_comm k 8] at w
  apply (mul_le_mul_iff_of_pos_left (Moments.power_pos ht 8)).mp
  rw [Semiring.pow_add,Semiring.pow_add]
  grind

/-- G denotes the squared modulus after all m low spectral factors
    have been squared and multiplied into the function. -/
structure PoleData (G F : Plane R) (Z t : R) (m p : Nat) : Prop where
  edge : ∀ x y, rad 0 x y = (8*t)^2 → t^8*G x y ≤ 2^(p+28*m)*Z^8*F Z 0
  cont : ∀ x y, rad 0 x y = (8*t)^2 → Near x y (Cont G)
  compare : ∀ x y, 16*rad t x y ≤ t^2 → F x y ≤ 2^(12*m)*G x y

theorem PoleData.small (hc : CompleteUnit R) (ht : 0 < t) (h : 4*t ≤ Z)
    (tan : Tangent F Z C) (pole : PoleData G F Z t m p)
    (below : Count.Band u i 0 t) (inside : Interior G 0 (8*t) u i)
    (kZ : Z < (k:R)*t)
    (anchor : ∃ x y, 16*rad t x y ≤ t^2 ∧ rad 0 x y ≤ 2*t^2 ∧
      tilt F Z C Z 0 < tilt F Z C x y*2^(7*n)) :
    i ≤ p+28*m+8*k+(7*n+12*m) := by
  obtain ⟨w,v,d,q,e⟩ := anchor
  have shift := unweight ht h tan d q e
  obtain ⟨pos,cmp⟩ := anchorTransfer tan.anchor shift (pole.compare _ _ d)
  exact smallDisk hc ht q below inside pole.cont pos
    (fun x y z => edgeTransfer ht h kZ tan.anchor cmp (pole.edge _ _ z))

#print axioms PoleData.small

end DiskProof
