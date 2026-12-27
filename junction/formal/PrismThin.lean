import PrismBridge
import PrismCash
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

theorem largeCash (cut : 1024000*s=1) :
    Cash s ((2:R)⁻¹) (2*giant R) (giant R) (2^8192) 16004 := by
  have p := budget cut
  have h : (2:R)^64*giant R≤2^8192 := by
    unfold giant
    rw [Moments.pow_mul_exp,←Semiring.pow_add]
    exact High.pow_mono (by grind) (by omega)
  have q := High.pow_mono (show (1:R)≤2 by grind) (show 8192+1≤16004 by omega)
  rw [Semiring.pow_succ] at q
  have n := High.pow_mono (show (1:R)≤2 by grind) (show 0≤8192 by omega)
  rw [Semiring.pow_zero] at n
  exact ⟨p.half,p.amount,⟨le_trans p.large.1 h,le_trans p.large.2
    (mul_le_mul_of_nonneg_left h sq_nonneg)⟩,⟨p.cap.1,by grind⟩,p.envelope⟩

theorem powerNat (n : Nat) : ((n+1:Nat):R)≤2^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.natCast_one]; exact le_refl _
  | succ n ih =>
    have l := Witness.castOne (R:=R) n
    rw [Semiring.pow_succ,Semiring.natCast_succ]
    grind

theorem thinBudget (hp : 0<c) (h : 2^tinyOrder N*c≤1)
    (a : 0<β) (b : 0≤x) (u : β*x≤1) (v : 1≤2*(β*c)*(1+2^8192)) :
    16*((N+1:Nat):R)*(((N+1:Nat):R)*(4^N*x))≤1 := by
  have g := High.pow_mono (show (1:R)≤2 by grind) (show 0≤8192 by omega)
  rw [Semiring.pow_zero] at g
  have y : x≤2^8194*c := by
    apply (mul_le_mul_iff_of_pos_left a).mp
    have := mul_le_mul_of_nonneg_right g (le_of_lt (mul_pos a hp))
    rw [show 8194=8192+2 by omega,Semiring.pow_add]
    grind
  have q := powerNat (R:=R) N
  have e := Moments.cast_nn (R:=R) (N+1)
  have f : (0:R)≤4^N := High.pow_nn (by grind) _
  have w := Count.product (mul_nonneg e e) (mul_nonneg f b)
    (Count.product e e q q) (mul_le_mul_of_nonneg_left y f)
  have k := mul_le_mul_of_nonneg_left w (show (0:R)≤16 by grind)
  have j : (2:R)^(N+N+2*N+8194+4)*c≤1 := by
    exact le_trans (mul_le_mul_of_nonneg_right (High.pow_mono (by grind : (1:R)≤2)
      (show N+N+2*N+8194+4≤tinyOrder N by unfold tinyOrder; omega)) (le_of_lt hp)) h
  rw [Semiring.pow_add,Semiring.pow_add,Semiring.pow_add,Semiring.pow_add,←Moments.pow_mul_exp,
    show (2:R)^2=4 by grind] at j
  grind

#print axioms thinBudget

end Prism
