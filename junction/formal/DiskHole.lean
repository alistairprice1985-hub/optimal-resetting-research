import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

def bot (Z t x y : R) := 16*Count.num Z t x y

def top (Z t x y : R) := 16*Count.den Z Z t x y

def cut (Z t : R) := Z^2*t^2

theorem square (p : 0 < t) : 0 < t^2 := by have := mul_pos p p; grind

theorem holeBound (ht : 0 < t) (h : 4*t ≤ Z) (inside : bot Z t x y ≤ cut Z t) :
    16*rad t x y ≤ t^2 ∧ 0 < x ∧ rad 0 x y ≤ 2*t^2 ∧
    0 ≤ top Z t x y ∧ top Z t x y ≤ 128*cut Z t := by
  have hz : 0 < Z := by grind
  have z := square hz
  have a : 16*((x-t)^2+y^2) ≤ t^2 := by
    apply (mul_le_mul_iff_of_pos_left z).mp
    unfold bot cut Count.num at inside
    grind
  have u := sq_nonneg (a:=x-t)
  have v := sq_nonneg (a:=y)
  have b : 3*t ≤ 4*x ∧ 4*x ≤ 5*t := by
    have := sq_nonneg (a:=4*(x-t)+t)
    have := sq_nonneg (a:=4*(x-t)-t)
    exact ⟨(mul_le_mul_iff_of_pos_left ht).mp (by grind),
      (mul_le_mul_iff_of_pos_left ht).mp (by grind)⟩
  have xx : 0 ≤ x := by grind
  have m := Count.product xx xx (show x ≤ 2*t by grind) (show x ≤ 2*t by grind)
  have l := mul_le_mul_of_nonneg_left b.2 (show 0 ≤ t by grind)
  refine ⟨a,by grind,by unfold rad; grind,?_⟩
  have w := mul_nonneg xx (show 0 ≤ Z-t by grind)
  have up := mul_le_mul_of_nonneg_left b.2 (show 0 ≤ Z by grind)
  have xt := mul_nonneg xx (show 0 ≤ t by grind)
  have p := mul_pos hz ht
  let d := Z^2-(Z-x)*(Z-t)
  have p1 : 0 ≤ 4*d := by unfold d; grind
  have p2 : 4*d ≤ 9*Z*t := by unfold d; grind
  have t1 := Count.product p1 p1 p2 p2
  have pt : 0 ≤ Z-t := by grind
  have q : Z-t ≤ Z := by grind
  have j := Count.product pt pt q q
  have t2 := Count.product (show 0 ≤ 16*y^2 by grind) (sq_nonneg (a:=Z-t))
    (show 16*y^2 ≤ t^2 by grind) (show (Z-t)^2 ≤ Z^2 by grind)
  have nn := mul_nonneg v (sq_nonneg (a:=Z-t))
  have := sq_nonneg (a:=d)
  have := mul_pos z (square ht)
  unfold top Count.den cut
  unfold d at *
  grind

theorem centerHole (ht : 0 < t) (h : 4*t ≤ Z) :
    cut Z t < bot Z t Z 0 ∧ 0 < top Z t Z 0 ∧ 0 < bot Z t Z 0 ∧
    Z*bot Z t Z 0 ≤ (Z-t)*top Z t Z 0 := by
  have hz : 0 < Z := by grind
  have z := square hz
  have l := square (show 0 < Z-t by grind)
  have c := mul_pos z (square ht)
  have s := mul_pos z l
  have u := mul_pos z z
  have m := mul_pos (mul_pos (show 0 < Z-t by grind) ht) (mul_pos z hz)
  have a := Count.product (show 0 ≤ t by grind) (show 0 ≤ t by grind)
    (show t ≤ Z-t by grind) (show t ≤ Z-t by grind)
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ Z^2 by grind)
  unfold bot top cut Count.num Count.den
  grind

theorem centerPower (ht : 0 < t) (h : 4*t ≤ Z)
    (d : (2*(p:R)+1)*Z < (n:R)*t) :
    2^p < (top Z t Z 0*(bot Z t Z 0)⁻¹)^n := by
  let u := bot Z t Z 0
  let v := top Z t Z 0
  obtain ⟨_,q,s,g⟩ := centerHole ht h
  change 0 < v at q
  change 0 < u at s
  change Z*u ≤ (Z-t)*v at g
  have m := Field.inv_mul_cancel (a:=u) (by grind)
  have w := Field.inv_mul_cancel (a:=v) (by grind)
  have c := mul_pos s (inv_pos_iff.mpr q)
  have a := mul_pos ht q
  have hz : 0 < Z := by grind
  have l : Z*(u*v⁻¹) ≤ Z-t := by
    apply (mul_le_mul_iff_of_pos_right q).mp
    rw [show Z*(u*v⁻¹)*v = Z*u by grind]
    exact g
  have e : u*v⁻¹ ≤ 1 := (mul_le_mul_iff_of_pos_left hz).mp (by grind)
  have j : u*v⁻¹*(v*u⁻¹)=1 := by grind
  change 2^p < (v*u⁻¹)^n
  by_cases z : (v*u⁻¹)^n ≤ 2^p
  · have := mul_le_mul_of_nonneg_right (extract c e j z) (show 0 ≤ Z by grind)
    have := mul_le_mul_of_nonneg_right l (Moments.cast_nn (R:=R) n)
    grind
  grind

#print axioms centerPower

end DiskProof
