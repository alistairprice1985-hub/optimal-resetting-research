import PrismCircle
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {z₀ z₁ z₂ z₃ : C R}
variable {α : Nat → R} {f₀ f₁ f₂ : Map R} {ξ η ζ : Nat → C R}

theorem derivativeCap (i : 1≤4096*x) (y : 2^80≤A) (p : 0≤B) (h : 4096*d=1)
    (m : d*(2*x*B)≤A^27) : B≤A^28 := by
  have g := mul_le_mul_of_nonneg_right i p
  have t := mul_le_mul_of_nonneg_left m (show (0:R)≤4096*4096 by grind)
  rw [show 4096*4096*(d*(2*x*B))=4096*(4096*d)*(2*x*B) by grind,h] at t
  have := mul_le_mul_of_nonneg_left y (High.pow_nn (show 0≤A by grind) 27)
  have := High.pow_nn (show 0≤A by grind) 27
  rw [Semiring.pow_succ]
  grind

theorem slitBound (hc : CompleteUnit R) (p : 0<a) (b : 32000*a^2=1)
    (hz : 1≤Z) (l : ∀ z,Slit z → Deriv f₀ z (f₁ z))
    (e : ∀ z : C R,1≤4096*z.re → mag (z*z)≤9*Z^2 → ∀ A : R,2^80≤A →
      1+2*mag (z*z)≤A^2 → mag (f₀ (z*z))≤A^27)
    (c : a≤4*z₀.re) (u : mag z₀≤2*Z) :
    mag (f₁ (z₀*z₀))≤(2^80)^28*(1+mag z₀)^28 := by
  let d := (4096:R)⁻¹
  have y : 0<d := inv_pos_iff.mpr (by grind)
  have i : 4096*d=1 := Field.mul_inv_cancel (by grind)
  let A := 2^80*(1+mag z₀)
  have k : 2^80≤A := by
    unfold A
    have := mul_nonneg (show (0:R)≤2^80 by grind) (magNN z₀)
    grind
  have g : 1≤4096*mag z₀ := by
    have f := (circleBounds (z₁:=real 0) i p b c u hz
      (by rw [magReal (le_refl _)]; exact le_of_lt y)).1
    rw [zeroAdd] at f
    have := (coordinates z₀).1
    grind

  have h := (l _ (slitSq (show 0<z₀.re by grind))).sqArg
  have t := cauchy hc y h (by
    intro x y₀ q
    have m : mag (C.mk x y₀)≤d := sq_le (le_of_lt y) (by
      rw [magSq]; unfold rad at q; dsimp; grind)
    have v := (circleBounds i p b c u hz m).1
    exact (l _ (slitSq (show 0<(z₀+C.mk x y₀).re by grind))).sqArg.germ.down)
    (High.pow_nn (show 0≤A by grind) 27) (by
      intro v q
      obtain ⟨b₀,c₀,g⟩ := circleBounds i p b c u hz (show mag v≤d by grind)
      exact e _ b₀ c₀ A k g)
  rw [magMul,magMul,magReal (show (0:R)≤2 by grind)] at t
  rw [←Moments.pow_mul_base]
  exact derivativeCap g k (magNN _) i t

#print axioms slitBound

end Prism
