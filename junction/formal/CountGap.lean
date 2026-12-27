import CountCell
import CountShift
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

/-- t=τ√K, Z=√(KR). The analytic zero count after clearing the
    spectral poles is multiplied by t. The eigenvalue count itself is
    deduced from cell data rather than assumed. -/
def Gap (n : Nat) (Z A D : R) :=
  ∀ t, 0 < t → 4*t ≤ Z → ∃ j : Nat,
    (n:R)*t ≤ A*(Z+t*(j:R)) ∧ Partition j (10*t) A D

theorem balancing (hc : CompleteUnit R) (hz : 1 ≤ Z) (hd : 1 ≤ D) :
    ∃ t : R, 0 < t ∧ 4*t ≤ Z ∧ 16*t^2*D = Z := by
  have u := one hz hd
  have q := mul_le_mul_of_nonneg_right u (show 0 ≤ Z*D by grind)
  obtain ⟨x,l,h,p⟩ := root_interval hc (zero_lt_one (R:=R)) u
    (by grind : (1:R)^2 ≤ Z*D) (by grind)
  have pos : 0 < 4*D := by grind
  let t := x*(4*D)⁻¹
  have gt : 0 < t := mul_pos (by grind) (inv_pos_iff.mpr pos)
  have eq : t*(4*D) = x := by
    have := Field.inv_mul_cancel (a:=4*D) (by grind)
    unfold t; grind
  refine ⟨t,gt,(mul_le_mul_iff_of_pos_right (show 0 < D by grind)).mp (by grind),?_⟩
  have v : 16*t^2*D*D = Z*D := by rw [←eq] at p; grind
  have inv := Field.inv_mul_cancel (a:=D) (by grind)
  have := congrArg (fun y => y*D⁻¹) v
  grind

theorem gapBound (hc : CompleteUnit R) (hz : 1 ≤ Z) (ha : 1 ≤ A) (hd : 1 ≤ D)
    (gap : Gap n Z A D) : (n:R)^2 ≤ 400000*(A^3)^2*Z*D := by
  obtain ⟨t,ht,hz1,e⟩ := balancing hc hz hd
  obtain ⟨m,f,p⟩ := gap t ht hz1
  have q := spectralCount (show 0 < 10*t by grind) ha hd p
  have c := mul_le_mul_of_nonneg_left q (show 0 ≤ A*t by
    exact mul_nonneg (by grind) (by grind))
  have ia := one ha ha
  have v := mul_le_mul_of_nonneg_right ia (show 0 ≤ A*Z by
    exact mul_nonneg (by grind) (by grind))
  have w := congrArg (fun y => A^3*y) e
  dsimp only at w
  have est : 16*((n:R)*t) ≤ 36*A^3*Z := by grind
  have nn : 0 ≤ 16*((n:R)*t) := by
    have := mul_nonneg (cast_nn (R:=R) n) (show 0 ≤ t by grind)
    grind
  have sq := product nn nn est est
  have mul := mul_le_mul_of_nonneg_right sq (show 0 ≤ D by grind)
  have ex := congrArg (fun y => (n:R)^2*y) e
  dsimp only at ex
  have red : (n:R)^2 ≤ 81*A^6*Z*D := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < Z by grind)).mp
    grind
  have nn6 : 0 ≤ A^6 := by have := power_pos (show 0 < A by grind) 6; grind
  have pos := mul_nonneg nn6 (show 0 ≤ Z*D by have := one hz hd; grind)
  grind

#print axioms gapBound

end Count
