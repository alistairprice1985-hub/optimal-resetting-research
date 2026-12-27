import ArborCertified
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

def giant (R : Type) [Field R] := ((2:R)^80)^100

structure Cash (s E L B H : R) (p : Nat) : Prop where
  half : 0<E ∧ 2*E≤1
  amount : 65536≤B
  large : 0≤H ∧ 6*B≤(4*s)^2*H
  cap : B≤2^p ∧ 1+H≤2^p
  envelope : 2*B≤L ∧ L^2≤2^p*E^2

theorem budgetArithmetic (cut : 1024000*s=1) (p : 2^64≤B) (e : 2*E=1)
    (q : 2^n=16*B^2) : Cash s E (2*B) B (2^64*B) n := by
  have a : B≤B^2 := by have := mul_le_mul_of_nonneg_left p (show 0≤B by grind); grind
  have z := mul_le_mul_of_nonneg_left (show (1:R)≤2^64 by grind) (show 0≤B by grind)
  have v := congrArg (fun x => B*x^2) cut
  have u := congrArg (fun x => B^2*x^2) e
  have g : 1+2^64*B≤2^n → Cash s E (2*B) B (2^64*B) n := by
    intro i
    exact ⟨⟨by grind,by grind⟩,by grind,⟨by grind,by grind⟩,⟨by grind,i⟩,
      ⟨le_refl _,by rw [q]; grind⟩⟩
  have i : 2^64≤B := p
  have := mul_le_mul_of_nonneg_right i (show 0≤B by grind)
  exact g (by grind)

theorem budget (cut : 1024000*s=1) :
    Cash s ((2:R)⁻¹) (2*giant R) (giant R) (2^64*giant R) 16004 := by
  apply budgetArithmetic cut
  · unfold giant
    rw [Moments.pow_mul_exp]
    have h := High.pow_mono (show (1:R)≤2 by grind) (show 64≤80*100 by omega)
    exact h
  · exact Field.mul_inv_cancel (by grind)
  unfold giant
  rw [Moments.pow_mul_exp,Moments.pow_mul_exp]
  rw [show 16004=4+(80*100)*2 by omega,Semiring.pow_add,show (2:R)^4=16 by grind]

#print axioms budget

end Prism
