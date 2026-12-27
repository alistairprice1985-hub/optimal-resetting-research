import FixedEndFloor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Y Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}

/-- In the small-rate comparison both physical arms use the same
    normalized test patch, adjacent to the end of the optical core. -/
structure Patch (w : R → R) (A Δ T L e : R) : Prop where
  start : 0≤A
  reach : A≤Δ
  step : 128*Δ=e
  fit : A+Δ≤L
  value : ∀ t, A<t → t<A+Δ → w t=T

theorem Patch.test (u : Patch w₀ A Δ T L e) (p : Trace w₀ L K r f g)
    (ep : 0<e) (a0 : 0≤a) (lim : e*a≤16) (mass : 256*a≤e*T*r) :
    a≤ -g 0 := by
  have m := u.step
  have h : 2*a*(A+Δ)≤1 := by
    have := mul_le_mul_of_nonneg_left u.reach a0
    have := congrArg (fun z=>a*z) m
    grind
  have d : 2*a≤Δ*(T*r) := by
    have := congrArg (fun z=>z*T*r) m
    grind
  apply localFloor p u.start (by grind) u.fit a0 h d
  intro t i j
  rw [u.value _ i j]
  exact le_refl _

theorem Patch.short (u : Patch w₀ A Δ T L e) (p : Trace w₀ L K r f g)
    (ep : 0<e) (cut : e*x≤1) (eq : r*B=x^2-1) (xp : 1≤x)
    (cap : 8192*B≤T) (bp : 0<B) :
    16*e*(x^2-1)≤ -g 0 := by
  have nn := mul_nonneg p.rp (le_of_lt bp)
  have lp := mul_nonneg (le_of_lt ep) (show 0≤x by grind)
  apply u.test p ep
  · have := mul_nonneg (le_of_lt ep) (show 0≤x^2-1 by grind)
    grind
  · have := powWeak lp cut 2
    have := sq_nonneg (a:=e)
    grind
  have m := mul_le_mul_of_nonneg_right cap p.rp
  have t := mul_le_mul_of_nonneg_left (show 4096*(x^2-1)≤T*r by grind) (le_of_lt ep)
  grind

theorem Patch.long (u : Patch w₀ A Δ T L e) (p : Trace w₀ L K r f g)
    (ep : 0<e) (eq : r*B=x^2-1) (qp : 1≤q)
    (cap : 8192*q*B≤e*T) (bp : 0<B) :
    (e*q*(x^2-1)≤1 → 16*q*(x^2-1)≤ -g 0) ∧
    (1≤e*q*(x^2-1) → 16≤e*(-g 0)) := by
  have nn := mul_nonneg p.rp (le_of_lt bp)
  have lp := mul_nonneg (show 0≤q by grind) (show 0≤x^2-1 by grind)
  have m := mul_le_mul_of_nonneg_right cap p.rp
  have y := congrArg (fun t=>q*t) eq
  have z : 4096*q*(x^2-1)≤e*T*r := by grind
  constructor
  · intro s
    exact u.test p ep (by grind) (by grind) (by grind)
  intro s
  have i := inv_pos_iff.mpr ep
  have j := Field.mul_inv_cancel (show e≠0 by grind)
  have b : 256*(16*e⁻¹)≤e*T*r := by
    refine le_trans ?_ z
    apply (mul_le_mul_iff_of_pos_left ep).mp
    grind
  have k := mul_le_mul_of_nonneg_left (u.test p ep (by grind) (by grind) b) (le_of_lt ep)
  grind

#print axioms Patch.short
#print axioms Patch.long
end Optical.Taper.End
