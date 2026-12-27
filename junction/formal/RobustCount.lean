import RobustScale
import DiskPower
import DiskLink
import MomentsTail
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}


theorem exponent (v : 2≤q) (l : i≤j) : q^i≤q^j := by
  induction l with
  | refl => exact le_refl _
  | @step n _ ih =>
    rw [Semiring.pow_succ]
    have a := power_pos (show 0<q by grind) n
    have := mul_le_mul_of_nonneg_left v (le_of_lt a);grind

theorem cover (hc : CompleteUnit R) (v : 2≤q) (A : R) :
    ∃ k:Nat, 1≤k ∧ A≤q^(26*(k+1)) ∧ (k=1 ∨ q^(26*k)≤A) := by
  have low : 1≤q^(26*(1+1)) := by
    have h := exponent v (Nat.zero_le (26*(1+1)))
    rw [Semiring.pow_zero] at h;exact h
  by_cases a : A≤1
  · exact ⟨1,by omega,le_trans a low,.inl rfl⟩
  obtain ⟨n,h,dummy⟩ := DiskProof.stepCount hc (show (0:R)<1 by grind) (show 0<A by grind)
  have u : A≤q^(26*(n+1)) := by
    have j := DiskProof.powLinear (R:=R) n
    have p := le_trans (pow_le (by grind) v n) (exponent v (j:=26*(n+1)) (by omega))
    grind
  clear h dummy
  induction n with
  | zero =>
    exact ⟨1,by omega,le_trans u (exponent v (by omega)),.inl rfl⟩
  | succ n ih =>
    by_cases l : A≤q^(26*(n+1))
    · exact ih l
    exact ⟨n+1,by omega,u,.inr (by grind)⟩

theorem pay (v : 2≤q) (k : Nat) : (4096*q)^(2*k)≤q^(26*k) := by
  have w := pow_le (show (0:R)<2 by grind) v 12
  have u : 4096*q≤q^13 := by
    have := mul_le_mul_of_nonneg_right w (show 0≤q by grind)
    grind
  have h := pow_le (show 0<4096*q by grind) u (2*k)
  rw [pow_mul_exp,show 13*(2*k)=26*k by omega] at h
  exact h

theorem count (v : 2≤q) (l : 1≤k) (a : A≤q^(26*(k+1))) : 1+4*A≤q^(55*k) := by
  have w : 1≤q^(26*(k+1)) := by
    have h := exponent v (Nat.zero_le (26*(k+1)))
    rw [Semiring.pow_zero] at h;exact h
  have j := pow_le (show (0:R)<2 by grind) v 3
  have e := mul_le_mul_of_nonneg_right j (show 0≤q^(26*(k+1)) by grind)
  apply le_trans _ (exponent v (i:=3+26*(k+1)) (by omega))
  rw [Semiring.pow_add];grind
#print axioms cover
#print axioms count
end Robust
