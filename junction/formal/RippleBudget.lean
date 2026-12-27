import RipplePlan
import RobustCount

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

theorem dyad (d₀ : Nat) : ((2^d₀:Nat):R)=(2:R)^d₀ := by
  induction d₀ with
  | zero => rw [Nat.pow_zero,Semiring.pow_zero];grind
  | succ d₀ ih => rw [Nat.pow_succ,Semiring.natCast_mul,Semiring.pow_succ,ih];grind

theorem base (d₀ : Nat) : 1≤(2:R)^d₀ := by
  have := High.pow_mono (a:=(2:R)) (by grind) (Nat.zero_le d₀)
  rw [Semiring.pow_zero] at this;exact this

theorem exceeds (d₀ : Nat) : d₀+1≤2^d₀ := by
  induction d₀ with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ];omega

theorem size_bound (d₀ : Nat) :
    size R (d₀+10)≤(2:R)^(13+d₀) := by
  unfold size span
  rw [Semiring.natCast_add,Semiring.natCast_mul,dyad,Semiring.pow_add,Semiring.pow_add]
  have := base (R:=R) d₀
  grind

theorem weight_eq (d₀ : Nat) :
    weight R (d₀+10)=(2:R)^(20480*2^d₀:Nat) := by
  unfold weight
  rw [show (32:R)=2^5 by grind,pow_mul_exp,
    show 5*(4*2^(d₀+10))=20480*2^d₀ by rw [Nat.pow_add];omega]

theorem subbudget (d₀ : Nat) :
    8*4096*(2:R)^d₀*size R (d₀+10)*weight R (d₀+10)≤(2:R)^(32768*2^d₀:Nat) := by
  rw [weight_eq]
  have q := mul_le_mul_of_nonneg_left (size_bound (R:=R) d₀)
    (show 0≤8*4096*(2:R)^d₀ by have := base (R:=R) d₀;grind)
  apply le_trans (mul_le_mul_of_nonneg_right q
    (le_of_lt (power_pos (show (0:R)<2 by grind) _)))
  rw [show (8:R)*4096=2^15 by grind,←Semiring.pow_add,←Semiring.pow_add,←Semiring.pow_add]
  exact High.pow_mono (by grind) (by have := exceeds d₀;omega)

theorem budget (h : 0<α) (u : α*(2:R)^(65536*2^n:Nat)≤1) :
    1024*α≤1 ∧ size R (n+10)*α≤1 ∧ 64*noise ((2:R)^n) α (n+10)^2≤α := by
  have o (i : Nat) (hi : i≤65536*2^n) :
      α*(2:R)^i≤1 := le_trans (mul_le_mul_of_nonneg_left
        (High.pow_mono (by grind) hi) (le_of_lt h)) u
  have r := exceeds n
  refine ⟨by have := o 10 (by omega);grind,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left (size_bound (R:=R) n) (le_of_lt h)
    have := o (13+n) (by omega)
    grind
  let z := noise ((2:R)^n) α (n+10)
  have q : 8*z≤α*(2:R)^(32768*2^n:Nat) := by
    have := mul_le_mul_of_nonneg_left (subbudget (R:=R) n) (le_of_lt h)
    unfold z noise;grind
  have b : 0≤8*z := by
    have g : 0<z := mul_pos (mul_pos (mul_pos (mul_pos (by grind) h)
      (power_pos (by grind) _)) (span_pos _ _)) (power_pos (by grind) _)
    grind
  have j := product b b q q
  have y := mul_le_mul_of_nonneg_left u (le_of_lt h)
  rw [show (65536*2^n:Nat)=32768*2^n+32768*2^n by omega,Semiring.pow_add] at y
  change 64*z^2≤α
  grind

end Ripple

