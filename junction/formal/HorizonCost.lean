import HorizonEstimate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {d N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

theorem labels (ht : 0<t) (h : 4*t≤Z) (ha : 200000≤A) (kk : (k:R)*t≤Z+t)
    (nt : (n:R)*t ≤ (2*((200:Nat):R)+2)*Z)
    (top : (j:R)*t ≤ 6*(((200:Nat):R)+1)*Z)
    (low : i≤6*(7*n+200)+2*(100*N+723)+6+8*(k+1)) :
    ((i+j:Nat):R)*t ≤ A*(Z+t*(N:R)) := by
  have hn : i≤42*n+200*N+8*k+2660 := by omega
  have z := natCast_le_natCast_of_le (R:=R) _ _ hn
  simp only [Semiring.natCast_add,Semiring.natCast_mul,
    show ((200:Nat):R)=200 from Semiring.natCast_eq_ofNat 200,
    show ((42:Nat):R)=42 from Semiring.natCast_eq_ofNat 42,
    show ((8:Nat):R)=8 from Semiring.natCast_eq_ofNat 8,
    show ((2660:Nat):R)=2660 from Semiring.natCast_eq_ofNat 2660] at z nt top
  have := mul_le_mul_of_nonneg_right z (le_of_lt ht)
  have := mul_le_mul_of_nonneg_right ha (show 0≤Z by grind)
  have := mul_le_mul_of_nonneg_right (show 200≤A by grind) (mul_nonneg (le_of_lt ht) (cast_nn (R:=R) N))
  rw [Semiring.natCast_add]
  grind

variable [Euclidean R]

theorem Sheet.nn (h : Sheet F δ M d) (hp : 0<δ) : 0≤M := by
  obtain ⟨_,_,_,_,g,_,_,_,_,j,_⟩ := h.clear
  exact le_trans (magNN _) (j (real 0) (by rw [magReal (le_refl _)]; grind))

theorem payment (h : Sheet F δ (2^p*B) d) (hp : 0<δ)
    (z : Z^2=K*r) (up : 32*δ*B≤K*r*M) :
    δ*(2^p*B) ≤ 2^p*Z^2*M := by
  have := mul_nonneg (le_of_lt hp) (h.nn hp)
  have := mul_le_mul_of_nonneg_left up (High.pow_nn (show (0:R)≤2 by grind) p)
  rw [z]; grind

end Horizon
end Prism
