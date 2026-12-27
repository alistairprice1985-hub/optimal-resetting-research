import PrismFrame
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

theorem upperSeries (p : Realizes α U) (hr : 0<r)
    (hn : ∀ i,0≤α i) (h : ∀ i,6*r*α (i+1)≤α i) :
    5*r*(U r).d ≤ (U r).v := by
  have b := le_of_lt hr
  let f := term α r
  let g := term (delta α) r
  have l (i : Nat) : 6*r*g i≤(i+1:R)*f i := by
    have z := mul_le_mul_of_nonneg_right (h i)
      (mul_nonneg (Moments.cast_nn (R:=R) (i+1)) (High.pow_nn b i))
    simp only [f,g,term,delta,Semiring.natCast_succ] at *
    grind
  have a (n : Nat) :
      6*r*Moments.partialSum g n≤Moments.partialSum f n+r*Moments.partialSum g n-(n:R)*f n := by
    induction n with
    | zero => simp only [Moments.partialSum,Semiring.natCast_zero]; grind
    | succ n ih =>
      have y : r*g n=((n+1:Nat):R)*f (n+1) := by
        simp only [f,g,term,delta,Semiring.pow_succ]; grind
      have z := l n
      rw [Moments.partialSum,Moments.partialSum,Semiring.natCast_succ]
      rw [Semiring.natCast_succ] at y
      grind
  apply High.mulSup (p.grad r b).2 (show 0<5*r by grind)
  intro n
  have i : Moments.partialSum f n≤(U r).v := (p.val r b).1 n
  have z : 0≤(n:R)*f n := mul_nonneg (Moments.cast_nn _) (mul_nonneg (hn _) (High.pow_nn b _))
  have y := a n
  change 5*r*Moments.partialSum g n≤_
  grind

theorem lowerSeries (p : Realizes α U) (hr : 0<r) (hn : ∀ i,0≤α i) :
    (U r).v≤α 0+r*(U r).d := by
  have b := le_of_lt hr
  let f := term α r
  let g := term (delta α) r
  have u (n : Nat) : Moments.partialSum f (n+1)≤α 0+r*Moments.partialSum g n := by
    induction n with
    | zero => simp only [Moments.partialSum,f,term,Semiring.pow_zero]; grind
    | succ n ih =>
      have h : f (n+1)≤r*g n := by
        have y := mul_nonneg (Moments.cast_nn (R:=R) n)
          (mul_nonneg (hn (n+1)) (High.pow_nn b (n+1)))
        simp only [f,g,term,delta,Semiring.pow_succ,Semiring.natCast_succ] at *
        grind
      rw [Moments.partialSum,show Moments.partialSum g (n+1)=Moments.partialSum g n+g n from rfl]
      grind
  apply (p.val r b).2
  intro n
  cases n with
  | zero =>
    have := mul_nonneg b (p.signs r b).2.2.1
    have := hn 0
    rw [Moments.partialSum]; grind
  | succ n =>
    exact le_trans (u n) (by
      have z : Moments.partialSum g n≤(U r).d := (p.grad r b).1 n
      have := mul_le_mul_of_nonneg_left z b
      grind)

end Prism
