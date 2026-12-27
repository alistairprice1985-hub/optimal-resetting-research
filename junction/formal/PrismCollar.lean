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

theorem collarCap (i : 1≤65536*x) (y : 2^80≤A) (p : 0≤B) (h : 65536*d=1)
    (m : d*(2*x*B)≤A^n) : B≤A^(n+1) := by
  have g := mul_le_mul_of_nonneg_right i p
  have t := mul_le_mul_of_nonneg_left m (show (0:R)≤65536*65536 by grind)
  rw [show 65536*65536*(d*(2*x*B))=65536*(65536*d)*(2*x*B) by grind,h] at t
  have := mul_le_mul_of_nonneg_left y (High.pow_nn (show 0≤A by grind) n)
  have := High.pow_nn (show 0≤A by grind) n
  rw [Semiring.pow_succ]
  grind


theorem collar (hc : CompleteUnit R) (hr : 65536*r=1) (hz : 2≤65536*z₀.re)
    (l : ∀ z,Slit z → Deriv f₀ z (f₁ z)) (k : 2^80≤A)
    (e : ∀ v,mag v≤r → mag (f₀ ((z₀+v)*(z₀+v)))≤A^n) :
    mag (f₁ (z₀*z₀))≤A^(n+1) := by
  have y : 0<r := by grind
  have h := (l _ (slitSq (show 0<z₀.re by grind))).sqArg
  have t := cauchy hc y h (by
    intro x y₀ q
    have m : mag (C.mk x y₀)≤r := sq_le (le_of_lt y) (by
      rw [magSq]; unfold rad at q; dsimp; grind)
    have v := (coordinates (C.mk x y₀)).1
    exact (l _ (slitSq (show 0<(z₀+C.mk x y₀).re by rw [addRe]; grind))).sqArg.germ.down)
    (High.pow_nn (show 0≤A by grind) n) (fun v q => e v (by grind))
  rw [magMul,magMul,magReal (show (0:R)≤2 by grind)] at t
  exact collarCap (by have := (coordinates z₀).1; grind) k (magNN _) hr t
theorem collarBounds (hr : 65536*r=1) (p : 0<a) (b : 1024000*a^2=1)
    (c : a≤4*z₀.re) (u : mag z₀≤2*Z) (hz : 1≤Z) (l : mag z₁≤2*r) :
    2≤65536*(z₀+z₁).re ∧ mag ((z₀+z₁)*(z₀+z₁))≤9*Z^2 ∧
    1+2*mag ((z₀+z₁)*(z₀+z₁))≤(2^80*(1+mag z₀))^2 := by
  have d : 1≤1024*a := by
    have e := sq_le (a:=(1:R)) (b:=1024*a) (by grind) (by grind)
    exact e
  have f := (coordinates z₁).1
  have v := magAdd z₀ z₁
  have w := magNN z₀
  have h := magNN (z₀+z₁)
  have i := YLow.product h h (show mag (z₀+z₁)≤3*Z by grind)
    (show mag (z₀+z₁)≤3*Z by grind)
  have j := YLow.product h h (show mag (z₀+z₁)≤1+mag z₀ by grind)
    (show mag (z₀+z₁)≤1+mag z₀ by grind)
  have := sq_nonneg (a:=mag z₀)
  rw [magMul,addRe]
  constructor
  · grind
  constructor <;> grind

end Prism
