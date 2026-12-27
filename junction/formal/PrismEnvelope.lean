import PrismCoefficients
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

variable {α : Nat → R}

theorem equiv (f : Nat → R) (n : Nat) : partialSum f n=Moments.partialSum f n := by
  induction n with
  | zero => rfl
  | succ n h => rw [partialSum,Moments.partialSum,h]

theorem dominate (h : High.Sum α z) (p : ∀ i,0≤α i) (cap : 2*α 0≤B)
    (q : ∀ i,2*α (i+1)≤α i) : Dominated z B := by
  refine ⟨α,α,p,fun _ => le_refl _,cap,q,?_,?_⟩
  · intro n; rw [equiv]; exact h.1 n
  intro b w; exact h.2 b (fun n => by rw [←equiv]; exact w _)

theorem shiftSum (h : High.Sum α z) (p : 0≤α 0) : High.Sum (shift α) (z-α 0) := by
  have a (n : Nat) : Moments.partialSum α (n+1)=α 0+Moments.partialSum (shift α) n := by
    induction n with
    | zero => simp only [Moments.partialSum]; grind
    | succ n ih => rw [Moments.partialSum,ih,Moments.partialSum]; unfold shift; grind
  constructor
  · intro n; have e := h.1 (n+1); rw [a] at e; grind
  intro b q
  have t : 0≤b := q 0
  have := h.2 (b+α 0) (by
    intro n
    cases n with
    | zero => rw [Moments.partialSum]; grind
    | succ n => rw [a]; have := q n; grind)
  grind

theorem geometric (u : ∀ i,0≤α i) (h : ∀ i,2*α (i+1)≤K*α i)
    (hr : 0≤r) (s : 2*K*r≤1) (i : Nat) : 4*term α r (i+1)≤term α r i := by
  have e := mul_le_mul_of_nonneg_right (h i) (High.pow_nn hr (i+1))
  have z := mul_le_mul_of_nonneg_right s (mul_nonneg (u i) (High.pow_nn hr i))
  simp only [term,Semiring.pow_succ] at e ⊢
  grind

theorem series (p : Realizes α U) (u : ∀ i,0≤α i) (h : ∀ i,2*α (i+1)≤K*α i)
    (hr : 0≤r) (s : 2*K*r≤1) :
    YLow.Segment K (α 0) (U r) ∧ Dominated (U r).v (2*α 0) := by
  have z : ∀ i,0≤term α r i := fun i => mul_nonneg (u _) (High.pow_nn hr _)
  have i : term α r 0=α 0 := by unfold term; rw [Semiring.pow_zero]; grind
  have a := geometric u h hr s
  have b (k : Nat) : 2*term α r (k+1)≤term α r k := by have := a k; have := z (k+1); grind
  refine ⟨⟨u _,?_,?_,(p.signs r hr).2.2.2⟩,dominate (p.val _ hr) z (by rw [i]; exact le_refl _) b⟩
  · rw [←i]
    exact dominate (shiftSum (p.val _ hr) (z 0)) (fun _ => z _) (b 0) (fun _ => b _)
  apply dominate (p.grad _ hr)
  · intro k
    exact mul_nonneg (mul_nonneg (u _) (Moments.cast_nn _)) (High.pow_nn hr _)
  · have := h 0
    simp only [term,delta,Semiring.pow_zero,Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  intro k
  have m := mul_le_mul_of_nonneg_right (geometric (α:=shift α) (fun i => u _) (fun i => h _) hr s k) (Moments.cast_nn (R:=R) (k+1))
  have g := mul_nonneg (mul_nonneg (u (k+2)) (High.pow_nn hr (k+1))) (Moments.cast_nn (R:=R) k)
  simp only [delta,term,shift,Semiring.natCast_succ] at m g ⊢
  grind

end Prism
