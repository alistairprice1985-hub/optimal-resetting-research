import PrismSmall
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

theorem nearTwo (u : mag (z₀-real 1)≤13*s) (b : 1024000*s=1) : mag z₀≤2 := by
  have h := magAdd (z₀-real 1) (real 1)
  rw [show z₀-real 1+real 1=z₀ by apply Bridge.ext <;> simp <;> grind,magReal zero_le_one] at h
  grind

theorem whisker {x' : C R} (b : 1024000*s=1) (i : mag z₀≤13*s)
    (g : mag (z₁-real 1)≤13*s) (h : mag z₂≤2)
    (q : mag (z₃-real 1)≤13*s) (y : mag x'≤720) :
    16*mag ((z₁+z₀*z₂*x')*z₃-real 1)≤1 := by
  have j := nearTwo q b
  have d := Count.product (magNN _) (magNN _) i h
  rw [←magMul] at d
  have e := Count.product (magNN _) (magNN _) d y
  rw [←magMul] at e
  have p := magAdd (z₁-real 1) (z₀*z₂*x')
  have u := Count.product (magNN _) (magNN _) p j
  rw [←magMul] at u
  have w := magAdd ((z₁-real 1+z₀*z₂*x')*z₃) (z₃-real 1)
  rw [show (z₁-real 1+z₀*z₂*x')*z₃+(z₃-real 1)=(z₁+z₀*z₂*x')*z₃-real 1 by
    apply Bridge.ext <;> simp <;> grind] at w
  grind

theorem Ray.one (p : Ray K c L U f₀) (a : c*L=1) (b : 1024000*s=1)
    (i : mag z₀≤13*s) : mag (f₀ z₀-real 1)≤13*s := by
  have q := p.near _ (show 2*mag z₀≤1 by grind)
  rw [a,Semiring.mul_one] at q
  exact le_trans q i

theorem Ray.two (p : Ray K 1 L U f₀) (a : 0≤L) (l : L≤1) (b : 1024000*s=1)
    (i : mag z₀≤13*s) : mag (f₀ z₀)≤2 := by
  have q := p.near _ (show 2*mag z₀≤1 by grind)
  rw [Semiring.one_mul] at q
  have h := magAdd (f₀ z₀-real L) (real L)
  rw [show f₀ z₀-real L+real L=f₀ z₀ by apply Bridge.ext <;> simp <;> grind,magReal a] at h
  have := mul_le_mul_of_nonneg_left l (magNN z₀)
  grind

end Prism
