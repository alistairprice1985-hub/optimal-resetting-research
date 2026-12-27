import PrismScaled
import PrismTwice
import PrismNear
import BackdropGrowth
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

theorem small (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (q : Realizes α U) (h : ∀ i,2*α (i+1)≤K*α i)
    (k : 0<K) (l : 2*mag z₀≤1) :
    mag (extension hc p (real K⁻¹*z₀)-real (α 0))≤mag z₀*α 0 := by
  obtain ⟨V,f⟩ := p.offset.realize hc
  have y := inv_pos_iff.mpr k
  have j := magNN z₀
  have m := Field.mul_inv_cancel (show K≠0 by grind)
  have v := (lift hc p.offset f).bound (real K⁻¹*z₀)
  rw [magMul,magReal (le_of_lt y)] at v
  have u := quarterSeries p.offset.nn (fun i => h (i+1)) f (mul_nonneg (le_of_lt y) j)
    (by rw [Semiring.mul_assoc 2,←Semiring.mul_assoc K,m,Semiring.one_mul]; exact l)
  change 3*(V _).v≤4*α 1 at u
  have e : mag (extension hc p.offset (real K⁻¹*z₀))≤K*α 0 :=
    by have := h 0; have := p.nn 1; grind
  rw [Backdrop.expandOnce hc p,
    show ∀ x y : C R,x+y-x=y by intros; apply Bridge.ext <;> simp <;> grind,
    magMul,magMul,magReal (le_of_lt y)]
  have := mul_le_mul_of_nonneg_left e (mul_nonneg (le_of_lt y) j)
  rw [show K⁻¹*mag z₀*(K*α 0)=K*K⁻¹*(mag z₀*α 0) by grind,m,Semiring.one_mul] at this
  exact this

structure Ray (K c l : R) (U : R → Jet R) (f : Map R) : Prop extends Scaled K c U f where
  twice : Twice Slit f
  near : ∀ z,2*mag z≤1 → mag (f z-real (c*l))≤mag z*(c*l)

theorem ray (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (q : Realizes α U) (h : ∀ i,2*α (i+1)≤K*α i) (k : 0<K)
    (e : 0≤c) (v : α 0=L) : ∃ f,Ray K c L U f := by
  let f := extension hc p
  have a := lift hc p q
  have i := inv_pos_iff.mpr k
  refine ⟨fun z => real c*f (real K⁻¹*z),⟨⟨(Bridge.Entire.const _).mul
    (composeEntire a.entire ((Bridge.Entire.const _).mul Bridge.Entire.id)),?_,?_⟩,
    (Twice.const _).mul ((seriesTwice hc p).compose ((Twice.const _).mul Twice.id)),?_⟩⟩
  · intro t ht
    rw [show real K⁻¹*real t=real (K⁻¹*t) by apply Bridge.ext <;> simp <;> grind]
    unfold f; rw [a.agree _ (le_of_lt (mul_pos i ht))]
    apply Bridge.ext <;> simp <;> grind
  · intro z
    rw [magMul,magReal e]
    have g := a.bound (real K⁻¹*z)
    rw [magMul,magReal (le_of_lt i)] at g
    exact mul_le_mul_of_nonneg_left g e
  intro z hz
  rw [show ∀ x : C R, real c*x-real (c*L)=real c*(x-real L) by
    intro; apply Bridge.ext <;> simp <;> grind,magMul,magReal e,←v]
  exact le_trans (mul_le_mul_of_nonneg_left (small hc p q h k hz) e) (by grind)

#print axioms ray

end Prism
