import PrismEntire
import PrismOffset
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

theorem realSum (h : High.Sum α t) (p : ∀ i,0≤α i) :
    Summed (fun i => real (α i)) (real t) := by
  have e (n : Nat) : total (fun i => real (α i)) n=real (Moments.partialSum α n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,ih,Moments.partialSum]
      apply Bridge.ext <;> simp <;> grind
  intro x hx
  obtain ⟨d,k,l,_⟩ := smaller hx hx
  obtain ⟨n,y⟩ := h.approx p k
  refine ⟨n,?_⟩
  intro m hm
  have := h.1 m
  have := y m hm
  rw [e,show ∀ s,real t-real s=real (t-s) by intro s; apply Bridge.ext <;> simp <;> grind,magReal (by grind)]
  grind

theorem realPower (t : R) (n : Nat) : pow (real t) n=real (t^n) := by
  induction n with
  | zero => rw [pow,Semiring.pow_zero]
  | succ n ih =>
    rw [pow,ih,Semiring.pow_succ]
    apply Bridge.ext <;> simp <;> grind

structure Continuation (U : R → Jet R) (f₀ : Map R) : Prop where
  entire : Bridge.Entire f₀
  agree : ∀ t,0≤t → f₀ (real t)=real (U t).v
  bound : ∀ z,mag (f₀ z)≤(U (mag z)).v
  mono : ∀ s t,0≤s → s≤t → (U s).v≤(U t).v
  nn : ∀ t,0≤t → 0≤(U t).v

theorem lift (hc : CompleteUnit R) (p : Short.Taylor.Entire α) (q : Realizes α U) :
    Continuation U (extension hc p) := by
  have k : PositiveExpansion (extension hc p) (fun _ t => (U t).v) :=
    ⟨α,p.nn,q.val,fun z => (represents hc p z).limit⟩
  refine ⟨entire hc p,?_,k.bound,fun _ _ => seriesMono q p.nn,fun t i => (q.signs t i).2.1⟩
  intro t i
  have a := represents hc p (real t)
  have z : (fun j => real (α j)*pow (real t) j)=(fun j => real (term α t j)) := by
    funext j
    rw [realPower]
    unfold term
    apply Bridge.ext <;> simp <;> grind
  rw [z] at a
  exact uniqueSum a (realSum (q.val t i) (p.pos i))

theorem Continuation.times (p : Continuation U f₀) (q : Continuation V f₁) :
    Continuation (fun x => YLow.times (U x) (V x)) (fun z => f₀ z*f₁ z) := by
  refine ⟨p.entire.mul q.entire,?_,?_,?_,?_⟩
  · intro t h
    rw [p.agree t h,q.agree t h]
    apply Bridge.ext <;> simp [YLow.times] <;> grind
  · intro z
    rw [magMul]
    exact YLow.product (magNN _) (magNN _) (p.bound z) (q.bound z)
  · intro s t h l
    exact YLow.product (p.nn s h) (q.nn s h) (p.mono _ _ h l) (q.mono _ _ h l)
  intro t h; exact mul_nonneg (p.nn _ h) (q.nn _ h)

end Prism
