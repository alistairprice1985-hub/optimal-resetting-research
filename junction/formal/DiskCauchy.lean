import DiskOdd
import DiskHole
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {U V P Q : Plane R}

/-- Sharp first derivative Cauchy estimate proved from local Taylor
    data by applying the maximum principle to the odd difference
    divided by z. Both modulus bounds are squared. -/
theorem cauchy (hc : CompleteUnit R) (hr : 0 < r) (h : Chart0 r U V P Q)
    (bn : 0 ≤ B) (b : ∀ x y, rad 0 x y = r^2 → norm U V x y ≤ B) :
    r^2*norm P Q 0 0 ≤ B := by
  have p := square hr
  have t : ∀ i j, rad 0 i j = r^2 → ratio U V P Q i j*r^2 ≤ 4*B := by
    intro i j e
    have a := b i j e
    have c := b (-i) (-j) (by rw [mirrorRad,e])
    have d : delta U V i j ≤ 4*B := by
      have := sq_nonneg (a:=U i j+U (-i) (-j))
      have := sq_nonneg (a:=V i j+V (-i) (-j))
      unfold norm at a c
      unfold delta norm odd mirror
      grind
    rw [ratio,e,if_pos p,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
    exact d
  have l := maxPrinciple hc hr (h.ratio_reg.mul (Regular.const (r^2))) (by grind : 0 ≤ 4*B)
    t (show rad 0 0 0 ≤ r^2 by unfold rad; grind)
  have z : ratio U V P Q 0 0 = 4*norm P Q 0 0 := by
    rw [ratio,if_neg (show ¬0 < rad (0:R) 0 0 by unfold rad; grind)]
    unfold gain norm even mirror
    rw [show -(0:R)=0 by grind]; grind
  rw [z] at l
  grind

theorem Chart0.ofLadder {P Q : Nat → Plane R}
    (c : ∀ x y, rad 0 x y ≤ r^2 → Cont U x y ∧ Cont V x y)
    (h : ∀ x y, rad 0 x y < r^2 → Hol U V x y)
    (l : Ladder P Q 0 0 1)
    (e : Near 0 0 (fun i j => U i j = U 0 0 + P 0 i j ∧ V i j = V 0 0 + Q 0 i j)) :
    Chart0 r U V (P 1) (Q 1) := by
  refine ⟨c,h,l.hol,(l.cont 1 (by omega)).at,?_⟩
  apply (e.and (l.step 0 (by omega))).imp
  intro i j b
  obtain ⟨a,g⟩ := l.zero 0 (by omega)
  obtain ⟨u,v⟩ := b.2
  rw [b.1.1,b.1.2,u,v,a,g]; grind

#print axioms cauchy

end DiskProof
