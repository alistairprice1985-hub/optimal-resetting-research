import HarvestCount
import HarvestHeight
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {s t x y z a b c d e h u v w A B C D H K L M X Y Z δ α β γ ε : R}
variable {j i n m k N : Nat} {E : R → R}

namespace Harvest

theorem roomBound (p : 10^160<A) (kp : 1≤K) (eq : A=K*b^2*(1+(k:R))^2)
    (room : k=0 ∨ 2*b=1 ∧ (2:R)^k≤K) : (2:R)^k≤4*A := by
  rcases room with l|⟨j,s⟩
  · rw [l,Semiring.pow_zero]; grind
  have v := cast_nn (R:=R) k
  have u := sq_nonneg (a:=(k:R))
  have y := mul_le_mul_of_nonneg_left (show 1≤(1+(k:R))^2 by grind) (show 0≤K by grind)
  have f : 4*b^2=1 := by rw [show 4*b^2=(2*b)^2 by grind,j]; grind
  have d : 4*A=K*(1+(k:R))^2 := by
    rw [eq,show 4*(K*b^2*(1+(k:R))^2)=(4*b^2)*(K*(1+(k:R))^2) by grind,f,
      Semiring.one_mul]
  grind

theorem price (kp : 1≤K) (q : 128*(H-1)=(k:R))
    (cap : 10^86*(m:R)^4≤K*b^2*(1+(k:R))^2) :
    10^76*((2*m:Nat):R)^4≤K*b^2*H^2 := by
  have l := cast_nn (R:=R) k
  have v := pow_le (show 0<1+(k:R) by grind) (show 1+(k:R)≤128*H by grind) 2
  have r := mul_le_mul_of_nonneg_left v (mul_nonneg (show 0≤K by grind) (sq_nonneg (a:=b)))
  have := sq_nonneg (a:=(m:R)^2)
  rw [Semiring.natCast_mul]
  grind

end Harvest

open Harvest in
theorem harvest (hc : CompleteUnit R) (exp : Switch.BM.Exponential E) (k : Nat)
    (bp : 0<b) (sm : 2*b≤1) (kp : 1≤K) (x : 2≤X) (y : 2≤Y)
    (room : k=0 ∨ (2*b=1 ∧ (2:R)^k≤K ∧ (2:R)^k≤X ∧ (2:R)^k≤Y)) :
    K*b^2*(1+(k:R))^2 ≤ 10^160 ∨ ∃ m : Nat, ∃ H : R,
      1≤m ∧ 1≤H ∧ H^3≤((2*m:Nat):R) ∧ E (H/4)≤((2*m:Nat):R) ∧
      E (H/4)≤X ∧ E (H/4)≤Y ∧ 10^76*((2*m:Nat):R)^4≤K*b^2*H^2 ∧
      K*b^2*(1+(k:R))^2 ≤ 10^160*(m:R)^4 := by
  let A := K*b^2*(1+(k:R))^2
  by_cases small : A≤10^160
  · exact .inl small
  have p : 10^160<A := by grind
  obtain ⟨m,i,pos,l,t⟩ := Harvest.choice hc p
  obtain ⟨H,u,j⟩ := height (R:=R) k
  have r := roomBound p kp (b:=b) (k:=k) rfl (by grind)
  have g := spare p l
  have v := powers exp u j
  have a : H^3≤(m:R) := reflect16 (by grind) (by grind)
  have d : E (H/4)≤(m:R) := reflect16 (by grind) (by grind)
  have b₀ : (m:R)≤((2*m:Nat):R) := by rw [Semiring.natCast_mul]; grind
  refine .inr ⟨m,H,i,u,le_trans a b₀,le_trans d b₀,evaluate exp j x (by grind),
    evaluate exp j y (by grind),price kp j t,?_⟩
  change A≤10^160*(m:R)^4
  have := sq_nonneg (a:=(m:R)^2); grind

#print axioms harvest
end Optical.Taper
