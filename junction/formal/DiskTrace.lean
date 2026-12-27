import DiskOrder
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f : R → R} {F : Plane R}

/-- Near a selected positive frequency, the complex squared modulus
    on the real line is dominated by a bounded factor times f². -/
def Trace (K : R) (f : R → R) (F : Plane R) (x : R) :=
  ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ X b, x < X → X < x+δ → X^2 = K*b →
    F X 0 ≤ C*(f b)^2

theorem Trace.order (p : 0 < x) (hk : 0 < K) (eq : x^2 = K*a)
    (tr : Trace K f F x) (v : OrderBound f a n) :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ X, x < X → X < x+δ →
      F X 0 ≤ C*((X-x)^n)^2 := by
  obtain ⟨e,A,u,h,l⟩ := tr
  obtain ⟨d,B,j,t,m⟩ := v
  let L := (2*x+1)*K⁻¹
  have q := Field.inv_mul_cancel (a:=K) (by grind)
  have id : K*L = 2*x+1 := by unfold L; grind
  have pl : 0 < L := mul_pos (by grind) (inv_pos_iff.mpr hk)
  obtain ⟨r,pr,re,rs⟩ := smaller u (zero_lt_one (R:=R))
  obtain ⟨δ,z,z1,z2⟩ := smaller pr (mul_pos j (inv_pos_iff.mpr pl))
  have dl := (lt_mul_inv_iff_mul_lt _ _ pl).mp z2
  refine ⟨δ,A*B*(L^n)^2,z,mul_pos (mul_pos h t) (square (Moments.power_pos pl n)),?_⟩
  intro X px rr
  let b := X^2*K⁻¹
  have w : X^2=K*b := by unfold b; grind
  have pos : a < b := by
    apply (mul_lt_mul_iff_of_pos_left hk).mp
    have := mul_pos (show 0 < X-x by grind) (show 0 < X+x by grind)
    grind
  have small : b-a ≤ L*(X-x) := by
    apply (mul_le_mul_iff_of_pos_left hk).mp
    have := mul_pos (show 0 < X-x by grind) (show 0 < x+1-X by grind)
    rw [←Semiring.mul_assoc,id]; grind
  have n1 := mul_lt_mul_of_pos_right (show X-x < δ by grind) pl
  have g := l X b px (by grind) w
  have g1 := m b pos (by grind)
  have y := Moments.pow_le (show 0 < b-a by grind) small n
  rw [Moments.pow_mul_base] at y
  have nn := High.pow_nn (show 0 ≤ b-a by grind) n
  have b1 := Count.product nn nn y y
  have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ A*B by have := mul_pos h t; grind)
  have := mul_le_mul_of_nonneg_left g1 (show 0 ≤ A by grind)
  grind

#print axioms Trace.order

end DiskProof
