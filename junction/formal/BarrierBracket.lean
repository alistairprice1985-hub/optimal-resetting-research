import BarrierProduct
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI Arbor Prism.JunctionLink
namespace BarrierLink
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {b c d e r L B K M q ε : R} {n k j : Nat}
variable {f w₀ w₁ w₂ : R → R} {s : Nat → R} {hc : CompleteUnit R}

theorem bracket (hc : CompleteUnit R) (a : 0<q) (b : q≤M) :
    ∃ k:Nat, q*2^k≤M ∧ M≤q*2^(k+1) := by
  have check (n:Nat) (l : M≤q*2^n) : ∃ k:Nat, q*2^k≤M ∧ M≤q*2^(k+1) := by
    induction n with
    | zero =>
      refine ⟨0,?_,?_⟩ <;>rw [Semiring.pow_zero] at l <;>grind
    | succ n ih =>
      by_cases t : M≤q*2^n
      · exact ih t
      exact ⟨n,by grind,l⟩
  obtain ⟨n,h,_⟩:=DiskProof.stepCount hc a (lt_of_lt_of_le a b)
  have :=mul_le_mul_of_nonneg_left (DiskProof.powLinear n) (le_of_lt a)
  exact check n (by grind)

theorem full (hc : CompleteUnit R) (pd : 0<d) (pe : 0<e)
    (sel : L=1 ∨ L=d ∨ L=e) (lo : 0≤L) (hi : L≤1) (left : L≤d) (right : L≤e)
    (kp : 1≤K) (p : 0<ε) (u : ε≤1) (band : 1≤K*L^2*ε^10) :
    ∃ j n:Nat, (2:R)^j≤K*L^2 ∧ K*L^2≤2^(j+1) ∧ ε*(2:R)^n≤1 ∧ 1≤ε*2^(n+1) ∧
    UpperCount hc d e K (1+ε) (502*((j+1)*(n+1))) ∧
    ∃ k:Nat,1≤k ∧ (j+1)*(n+1)≤8388608*k ∧ Realizes hc d e K (1+ε) k := by
  have b:=mul_nonneg (show 0≤K by grind) (sq_nonneg (a:=L))
  have t:=mul_le_mul_of_nonneg_left (Moments.pow_le p u 10) b
  have a : 1≤K*L^2:=by grind
  obtain ⟨j,x,y⟩:=bracket hc zero_lt_one a
  rw [Semiring.one_mul] at x y
  obtain ⟨n,v,w⟩:=bracket hc p u
  exact ⟨j,n,x,y,v,w,product hc pd pe sel lo hi left right kp p u band x y v w⟩
#print axioms full
end BarrierLink

