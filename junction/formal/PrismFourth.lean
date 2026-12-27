import PrismContinue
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

theorem smallFourth (p : 0<t) (q : t≤r) (n : Nat) (l : n≤4) :
    t^4*r^n ≤ r^4*t^n := by
  obtain ⟨j,h⟩ : ∃ j,4=n+j := ⟨4-n,by omega⟩
  rw [h,Semiring.pow_add,Semiring.pow_add]
  have := mul_le_mul_of_nonneg_left (Moments.pow_le p q j)
    (mul_nonneg (High.pow_nn (le_of_lt p) n) (High.pow_nn (le_of_lt (lt_of_lt_of_le p q)) n))
  grind

theorem bigFourth (p : 0<t) (q : t≤r) (n : Nat) (l : 4≤n) :
    r^4*t^n ≤ t^4*r^n := by
  obtain ⟨j,h⟩ : ∃ j,n=4+j := ⟨n-4,by omega⟩
  rw [h,Semiring.pow_add,Semiring.pow_add]
  have := mul_le_mul_of_nonneg_left (Moments.pow_le p q j)
    (mul_nonneg (High.pow_nn (le_of_lt p) 4) (High.pow_nn (le_of_lt (lt_of_lt_of_le p q)) 4))
  grind

theorem fourth (p : 0<t) (q : t≤r) (s₀ : 0<s) (a : 1≤A) (h : t≤A*s) (n : Nat) :
    r^4*t^n+4*t^4*r^n ≤ 5*r^4*A^4*s^n+t^4*(n:R)*r^n := by
  have hr := lt_of_lt_of_le p q
  have u := le_of_lt (Moments.power_pos hr 4)
  have v := le_of_lt (Moments.power_pos p 4)
  have w := le_of_lt (Moments.power_pos hr n)
  by_cases l : n≤4
  · have i := smallFourth p q n l
    have b := Moments.pow_le p h n
    rw [Moments.pow_mul_base] at b
    have k := mul_le_mul_of_nonneg_right (High.pow_mono a l)
      (High.pow_nn (le_of_lt s₀) n)
    have := mul_le_mul_of_nonneg_left (le_trans b k) u
    have := mul_nonneg (mul_nonneg v (Moments.cast_nn n)) w
    grind
  have i := bigFourth p q n (by omega)
  have z : (5:R)≤(n:R) := by
    obtain ⟨j,rfl⟩ : ∃ j,n=j+5 := ⟨n-5,by omega⟩
    have := Moments.cast_nn (R:=R) j
    simp only [Semiring.natCast_succ]; grind
  have := mul_le_mul_of_nonneg_left z (mul_nonneg v w)
  have := mul_nonneg (mul_nonneg u (High.pow_nn (show 0≤A by grind) 4))
    (High.pow_nn (le_of_lt s₀) n)
  grind

theorem weightedMD (a : Nat → R) (r : R) (n : Nat) :
    r*dterm a r n = a n*(n:R)*r^n := by
  cases n <;> simp only [dterm,md,Semiring.natCast_zero,Semiring.pow_succ] <;> grind

end Prism
