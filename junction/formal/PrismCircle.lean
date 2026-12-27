import PrismLimit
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

theorem cauchy (hc : CompleteUnit R) (hr : 0<r) (h : Deriv f₀ z₀ z₁)
    (g : ∀ i j,DiskProof.rad 0 i j≤r^2 → Germ 3 f₀ (z₀+⟨i,j⟩))
    (k : 0≤B) (u : ∀ v,mag v=r → mag (f₀ (z₀+v))≤B) : r*mag z₁≤B := by
  obtain ⟨P,Q,a,b⟩ := h.chart g
  have y := DiskProof.cauchy hc hr a (sq_nonneg (a:=B)) (by
    intro i j e
    have l : mag (C.mk i j)=r := sq_eq (magNN _) (le_of_lt hr) (by
      rw [magSq]; unfold rad at e; dsimp; grind)
    have t := powWeak (magNN _) (u _ l) 2
    rw [magSq] at t
    exact t)
  rw [b] at y
  apply sq_le k
  rw [Moments.pow_mul_base,magSq]
  exact y

theorem circleBounds (hr : 4096*r=1) (p : 0<a) (b : 32000*a^2=1)
    (c : a≤4*z₀.re) (u : mag z₀≤2*Z) (hz : 1≤Z) (l : mag z₁≤r) :
    1≤4096*(z₀+z₁).re ∧ mag ((z₀+z₁)*(z₀+z₁))≤9*Z^2 ∧
    1+2*mag ((z₀+z₁)*(z₀+z₁))≤(2^80*(1+mag z₀))^2 := by
  have d : 2≤1024*a := by
    have e := sq_le (a:=(2:R)) (b:=1024*a) (by grind) (by grind)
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
