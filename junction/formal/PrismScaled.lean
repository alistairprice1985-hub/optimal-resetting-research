import PrismRoute
import PrismAdmittance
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

structure Scaled (K c : R) (U : R → Jet R) (f : Map R) : Prop where
  hol : Bridge.Entire f
  realAxis : ∀ t,0<t → f (real t)=real (c*(U (K⁻¹*t)).v)
  growth : ∀ z,mag (f z)≤c*(U (K⁻¹*mag z)).v

theorem Continuation.rescale (p : Continuation U f₀) (k : 0<K) (h : 0≤c) :
    ∃ f,Scaled K c U f := by
  have i := inv_pos_iff.mpr k
  refine ⟨fun z => real c*f₀ (real K⁻¹*z),
    (Bridge.Entire.const _).mul (composeEntire p.entire
      ((Bridge.Entire.const _).mul Bridge.Entire.id)),?_,?_⟩
  · intro t ht
    rw [show real K⁻¹*real t=real (K⁻¹*t) by apply Bridge.ext <;> simp <;> grind,
      p.agree _ (le_of_lt (mul_pos i ht))]
    apply Bridge.ext <;> simp <;> grind
  intro z
  rw [magMul,magReal h]
  have g := p.bound (real K⁻¹*z)
  rw [magMul,magReal (le_of_lt i)] at g
  exact mul_le_mul_of_nonneg_left g h

theorem Signal.bound (p : Signal K U f₀) (y : 2^80≤A)
    (i : 1≤4096*z₀.re) (l : 1+2*mag (z₀*z₀)≤A^2) :
    Witness.Size A 3 1 (f₀ (z₀*z₀)) := by
  have h := p.size z₀ i
  have a := DiskProof.powWeak (zero_le_one (R:=R)) i 2
  have b := mul_le_mul_of_nonneg_right a (magNN (f₀ (z₀*z₀)))
  have t := mul_le_mul_of_nonneg_left y (sq_nonneg (a:=A))
  have := High.pow_mono (show 1≤A by grind) (show 0≤2 by omega)
  rw [magMul] at l
  unfold Witness.Size
  grind

theorem totalSize {p s v w x y z : C R} (h : 2≤A)
    (e : Witness.Size A 10 1 p) (d : Witness.Size A 9 1 s)
    (f : Witness.Size A 18 1 v) (g : Witness.Size A 18 1 w)
    (l : Witness.Size A 3 1 x) (m : Witness.Size A 3 1 y)
    (t : Witness.Size A 2 1 z) :
    mag (p+s*x+v*y+w*(z*x*y))≤A^27 := by
  have a := (e.up h (show 10≤12 by omega)).sum h (d.times l)
  have b := (a.up h (show 13≤21 by omega)).sum h (f.times m)
  have c := (b.up h (show 22≤26 by omega)).sum h (g.times ((t.times l).times m))
  unfold Witness.Size at c
  rw [Semiring.mul_one] at c
  exact c

end Prism
