import DiskLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {F G : Plane R} {C : R} {u : Nat → R}

/-- The denominator is a squared distance to the reflected point
    in either open half-disk, and continuous across their diameter. -/
noncomputable def shield (t : R) : Plane R :=
  fun x y => (16*(x-t))^2+(t-16*least (fun _ b => b) (fun _ b => -b) x y)^2

theorem shieldCont (t x y : R) : Cont (shield t) x y :=
  ((Cont.const 16).mul (Cont.real.sub (Cont.const t))).sq.add
    ((Cont.const t).sub ((Cont.const 16).mul (Cont.imag.least Cont.imag.neg))).sq

theorem shieldLog (t x : R) (hy : y ≠ 0) : LogJet (shield t) x y := by
  have reg (s : R) : LogJet (fun i j => (16*(i-t))^2+(s+16*j)^2) x y := by
    refine ⟨512*(x-t),256,32*(s+16*y),256,?_,by grind⟩
    constructor <;> apply Taylor.exact <;> intro h <;> grind
  by_cases h : 0 < y
  · apply (reg t).localEq
    apply (Cont.imag.lower h).imp
    intro i j p
    unfold shield least
    split <;> grind
  apply (reg (-t)).localEq
  apply (Cont.imag.upper (show y < 0 by grind)).imp
  intro i j p
  unfold shield least
  split <;> grind

theorem shieldBounds (ht : 0 < t) (x y : R) :
    256*rad t x y+t^2 ≤ shield t x y ∧
    (16*rad t x y ≤ t^2 → shield t x y ≤ 32*t^2) := by
  have sx := sq_nonneg (a:=x-t)
  have v := sq_nonneg (a:=4*y-t)
  have w := sq_nonneg (a:=4*y+t)
  have s := square ht
  by_cases e : y ≤ 0
  · have := mul_le_mul_of_nonneg_left e (show 0 ≤ t by grind)
    unfold shield least rad
    split <;> grind
  have := mul_pos ht (show 0 < y by grind)
  unfold shield least rad
  split <;> grind

theorem shieldPower (ht : 0 < t) (n : Nat) (x y : R) :
    let Q := 64*t^2*(shield t x y)⁻¹
    0 < shield t x y ∧ 0 ≤ Q ∧ Q^n ≤ (2:R)^(6*n) ∧
    (t^2 = 4*rad t x y → Q^n ≤ 1) ∧ (16*rad t x y ≤ t^2 → (2:R)^n ≤ Q^n) := by
  dsimp only
  have s := square ht
  obtain ⟨g,h⟩ := shieldBounds ht x y
  have := radNN t x y
  have p : 0 < shield t x y := by grind
  have q := mul_pos (show 0 < 64*t^2 by grind) (inv_pos_iff.mpr p)
  refine ⟨p,by grind,?_,?_,?_⟩
  · rw [←Moments.pow_mul_exp]
    exact powWeak (by grind) (invUpper p (by grind)) _
  · intro e
    have w := powWeak (show 0 ≤ 64*t^2*(shield t x y)⁻¹ by grind)
      (invUpper p (show 64*t^2 ≤ 1*shield t x y by grind)) n
    rw [Semiring.one_pow] at w
    exact w
  intro e
  exact powWeak (by grind) (by
    have := h e
    apply (mul_le_mul_iff_of_pos_right p).mp
    rw [Semiring.mul_assoc, Field.inv_mul_cancel (by grind)]
    grind) _

end DiskProof
