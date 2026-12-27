import DepthCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}
namespace Depth
variable {qs : List R}

variable {E₀ : R→R}

def Stock (E : R→R) (b K X Y : R) (m : Nat) :=
  ∃H:R, 1≤H ∧ H^3≤((2*m:Nat):R) ∧ E (H/4)≤((2*m:Nat):R) ∧ E (H/4)≤X ∧
    E (H/4)≤Y ∧ 10^76*((2*m:Nat):R)^4≤K*b^2*H^2

open Harvest in
theorem crop (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (kp : 1≤K) (x : 2≤X) (y : 2≤Y)
    (room : k=0 ∨ (2*b=1 ∧ (2:R)^k≤K ∧ (2:R)^k≤X ∧ (2:R)^k≤Y))
    (p : 10^160<K*b^2*(1+(k:R))^2) :
    ∃ M:Nat,1≤M ∧ K*b^2*(1+(k:R))^2≤10^88*(M:R)^4 ∧
      ∀m:Nat,1≤m → m≤M → Stock E₀ b K X Y m:=by
  obtain ⟨M,i,pos,l,t⟩:=Harvest.choice hc p
  obtain ⟨H,u,j⟩:=height (R:=R) k
  have r:=roomBound p kp (b:=b) (k:=k) rfl (by grind)
  have g:=spare p l
  have v:=powers exp u j
  have a : H^3≤(M:R):=reflect16 (by grind) (by grind)
  have d : E₀ (H/4)≤(M:R):=reflect16 (by grind) (by grind)
  have q:=price kp j t
  rw [Semiring.natCast_mul] at q
  refine ⟨M,i,l,?_⟩
  intro m h hm
  have h₀:=natCast_le_natCast_of_le (R:=R) _ _ h
  rw [Semiring.natCast_one] at h₀
  obtain ⟨D,b₀,d₁,d₂,d₃,d₄⟩ :=adjust (b:=b) exp a d u kp (by grind) h₀ (natCast_le_natCast_of_le _ _ hm)
  exact ⟨D,b₀,d₁,d₂,le_trans d₃ (evaluate exp j x (by grind)),
    le_trans d₃ (evaluate exp j y (by grind)),d₄⟩
#print axioms crop
end Depth

end Optical.Taper
