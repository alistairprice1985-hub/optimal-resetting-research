import DepthShrink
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

variable {E₀:R→R}

theorem resale (u : α≤1) (p : 0<α) (lo : 1≤H) (l : α*H≤D)
    (kp : 1≤K) (q : 10^76*(2*M)^4≤K*b^2*H^2) :
    10^76*(2*(α*M))^4≤K*b^2*D^2 := by
  have s:=mul_le_mul_of_nonneg_left q (sq_nonneg (a:=α))
  have i:=pow_le p u 2
  have t:=mul_le_mul_of_nonneg_right i (mul_nonneg (sq_nonneg (a:=α)) (sq_nonneg (a:=M^2)))
  have j:=mul_le_mul_of_nonneg_left (pow_le (mul_pos p (show 0<H by grind)) l 2)
    (mul_nonneg (show 0≤K by grind) (sq_nonneg (a:=b)))
  grind (ematch := 0)

theorem adjust (exp : Switch.BM.Exponential E₀)
    (hi : H^3≤M) (e : E₀ (H/4)≤M) (lo : 1≤H)
    (kp : 1≤K) (q : 10^76*(2*M)^4≤K*b^2*H^2)
    (i : 1≤(m:R)) (l : (m:R)≤M) :
    ∃D:R,1≤D ∧ D^3≤((2*m:Nat):R) ∧ E₀ (D/4)≤((2*m:Nat):R) ∧
      E₀ (D/4)≤E₀ (H/4) ∧ 10^76*((2*m:Nat):R)^4≤K*b^2*D^2 := by
  have a : 0<M:=by grind
  let α:=(m:R)*M⁻¹
  have w : α*M=(m:R):=by
    unfold α
    rw [Semiring.mul_assoc,show M⁻¹*M=M*M⁻¹ by grind,Field.mul_inv_cancel (by grind),Semiring.mul_one]
  have p : 0<α:=mul_pos (by grind) (inv_pos_iff.mpr a)
  have u : α≤1:= (mul_le_mul_iff_of_pos_right a).mp (by rw [w];grind)
  obtain ⟨D,j,v,s,t,e₀⟩:=compress exp lo hi e p u (by rw [w];exact i)
  have f:=resale u p lo v kp q
  rw [w] at f s t
  rw [Semiring.natCast_mul]
  exact ⟨D,j,by grind,by grind,e₀,by grind⟩
#print axioms adjust
end Depth

end Optical.Taper
