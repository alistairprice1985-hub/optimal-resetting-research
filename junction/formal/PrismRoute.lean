import PrismContinue
import PrismGrowth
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

theorem composeEntire (h : Bridge.Entire f₀) (j : Bridge.Entire f₁) :
    Bridge.Entire (fun z => f₀ (f₁ z)) := by
  obtain ⟨g,a⟩ := h
  obtain ⟨u,b⟩ := j
  refine ⟨fun z => u z*g (f₁ z),?_⟩
  intro n z
  have p := a n (f₁ z)
  have q := b n z
  exact ⟨p.diff.comp q.diff,q.regular.mul (p.regular.comp q.primal),p.primal.comp q.primal⟩

structure Route (K c r : R) (U : R → Jet R) (q : Bridge.Curve R) : Prop where
  radial : Bridge.Radial q.complex q.f
  growth : Bridge.Growth (K*r) q.f
  entire : Bridge.Entire q.complex
  axis : ∀ t,0<t → q.complex (real (K*t))=real (c*(U t).v)
  anchor : q.f 0 (K*r)=c*(U r).v

theorem route (h : Continuation U f₀) (p : 0<K) (j : 0≤c) (hr : 0<r) (u : Prism.Radial r U) :
    ∃ q, Route K c r U q := by
  let q : Bridge.Curve R := ⟨fun _ t => c*(U (K⁻¹*t)).v,fun z => real c*f₀ (real K⁻¹*z)⟩
  have i := inv_pos_iff.mpr p
  have k : ∀ t,K⁻¹*(K*t)=t := by
    intro t
    rw [←Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.one_mul]
  refine ⟨q,⟨?_⟩,⟨?_,?_⟩,(Bridge.Entire.const _).mul
    (composeEntire h.entire ((Bridge.Entire.const _).mul Bridge.Entire.id)),?_,?_⟩
  · intro z
    change mag (real c*f₀ (real K⁻¹*z))≤c*(U (K⁻¹*mag z)).v
    rw [magMul,magReal j]
    apply mul_le_mul_of_nonneg_left _ j
    have v := h.bound (real K⁻¹*z)
    rw [magMul,magReal (le_of_lt i)] at v
    exact v
  · intro n t ht
    exact mul_nonneg j (h.nn _ (mul_nonneg (le_of_lt i) ht))
  · intro n t ht l
    change c*(U (K⁻¹*t)).v≤2^64*(c*(U (K⁻¹*(K*r))).v)
    rw [k]
    have w := mul_le_mul_of_nonneg_left l (le_of_lt i)
    rw [show K⁻¹*(9*(K*r))=9*(K⁻¹*(K*r)) by grind,k] at w
    have z := u (9*r) (by grind) (le_refl _)
    have a := h.mono _ _ (mul_nonneg (le_of_lt i) ht) w
    have := mul_le_mul_of_nonneg_left (le_trans a z.2) j
    grind
  · intro t ht
    change real c*f₀ (real K⁻¹*real (K*t))=_
    rw [show real K⁻¹*real (K*t)=real t by
      have := k t
      apply Bridge.ext <;> simp <;> grind,h.agree _ (le_of_lt ht)]
    apply Bridge.ext <;> simp <;> grind
  change c*(U (K⁻¹*(K*r))).v=c*(U r).v
  rw [k]

end Prism
