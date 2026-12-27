import BarrierPair
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI Arbor Prism.JunctionLink
namespace BarrierLink
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {b c d e r L B K M q ε : R} {n k j : Nat}
variable {f w₀ w₁ w₂ : R → R} {s : Nat → R} {hc : CompleteUnit R}

open Moments
theorem indices (p : 0<ε) (u : ε≤1) (band : 1≤M*ε^10)
    (hi : M≤2^(j+1)) (v : ε*(2:R)^n≤1) (ep : 1≤ε*2^(n+1)) :
    n≤j+1 ∧ M≤2^(j+n+2)*ε := by
  have m : 0<M:=by
    by_cases x : M≤0
    · have :=mul_le_mul_of_nonneg_right x (le_of_lt (power_pos p 10))
      grind
    grind
  have y :=pow_le p u 9
  have w : ε^10≤ε:=by
    have :=mul_le_mul_of_nonneg_right y (le_of_lt p)
    grind
  have a:=mul_le_mul_of_nonneg_left w (le_of_lt m)
  have k : (2:R)^n≤M:=by
    apply (mul_le_mul_iff_of_pos_left p).mp
    grind
  refine ⟨pow_reflect (by grind : (1:R)<2) (le_trans k hi),?_⟩
  have d:=mul_le_mul_of_nonneg_left ep (le_of_lt (power_pos (by grind : (0:R)<2) (j+1)))
  rw [show j+n+2=(j+1)+(n+1) by omega,Semiring.pow_add]
  grind

theorem convertBudget (h : n≤j+1) : 2+4*(j+n+2+22)*(n+1+4)≤502*((j+1)*(n+1)) := by
  have t:=Nat.mul_le_mul (show 4*(j+n+2+22)≤100*(j+1) by omega)
    (show n+1+4≤5*(n+1) by omega)
  have z : 1≤(j+1)*(n+1):=Nat.mul_le_mul (Nat.succ_pos j) (Nat.succ_pos n)
  have eq : 100*(j+1)*(5*(n+1))=500*((j+1)*(n+1)):=by grind
  omega

theorem product (hc : CompleteUnit R) (pd : 0<d) (pe : 0<e)
    (sel : L=1 ∨ L=d ∨ L=e) (lo : 0≤L) (hi : L≤1) (left : L≤d) (right : L≤e)
    (kp : 1≤K) (p : 0<ε) (u : ε≤1) (band : 1≤K*L^2*ε^10)
    (l : (2:R)^j≤K*L^2) (r : K*L^2≤2^(j+1)) (v : ε*(2:R)^n≤1) (w : 1≤ε*2^(n+1)) :
    UpperCount hc d e K (1+ε) (502*((j+1)*(n+1))) ∧
    ∃ k:Nat,1≤k ∧ (j+1)*(n+1)≤8388608*k ∧ Realizes hc d e K (1+ε) k := by
  obtain ⟨a,b⟩:=indices p u band r v w
  refine ⟨?_,fineLower hc lo hi left right kp p u band l v⟩
  intro b₀ c u₁ v₁ w₁ g f s M₁ m T o
  exact Nat.le_trans (fine hc pd pe sel p u (k:=n+1) (by grind) b g s o) (convertBudget a)
#print axioms product
end BarrierLink

