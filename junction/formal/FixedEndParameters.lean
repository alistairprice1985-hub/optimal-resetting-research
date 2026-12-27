import FixedEndSetup
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Y Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}
variable {mode : Boundary.Design R} {G₀ : Join.Grid E₀ n z d s L ε}

namespace EndSetup
variable (a₀ : EndSetup G₀ κ ℓ B e)
include a₀

theorem kp : 0<κ := by have := a₀.scale;grind

theorem inv : κ⁻¹≤2 := by
  apply (mul_le_mul_iff_of_pos_right a₀.kp).mp
  rw [Field.inv_mul_cancel (show κ≠0 by have := a₀.kp;grind)]
  exact a₀.scale

theorem bp : 1≤B := by
  have e := G₀.setup.exp
  have w : E₀ (-2*s)≤1 := le_trans (e.mono (y:=0) (by have := G₀.sp;grind)) (by rw [e.zero];exact le_refl _)
  have u := powWeak (le_of_lt (e.pos _)) w 2
  have l := a₀.floor
  have i : 0<B := (mul_lt_mul_iff_of_pos_right (square (e.pos (-2*s)))).mp (by grind)
  have := mul_le_mul_of_nonneg_left u (le_of_lt i)
  grind

theorem gridSpan : 1≤L := by
  apply (mul_le_mul_iff_of_pos_left a₀.ep).mp
  rw [Semiring.mul_one]
  exact le_trans a₀.top a₀.span

theorem inside (c : e*x≤1) : x≤L :=
  (mul_le_mul_iff_of_pos_left a₀.ep).mp (le_trans c a₀.span)

theorem retained : 0≤E₀ (2*s)-1 := by
  have t := G₀.setup.exp.mono (x:=0) (y:=2*s) (by have :=G₀.sp;grind)
  rw [G₀.setup.exp.zero] at t
  grind

theorem fits : E₀ (2*s)≤κ*ℓ+1 := by
  have := a₀.room
  have := a₀.ep
  grind

theorem positive : 0<κ*ℓ := by
  have := a₀.retained
  have := a₀.ep
  have := a₀.room
  grind

theorem tiny1 : ε≤1 := by
  have p := High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le (120*n))
  rw [Semiring.pow_zero] at p
  have := mul_le_mul_of_nonneg_left p (le_of_lt G₀.ep)
  have := a₀.tiny
  grind

theorem sufficient (h : 1≤q) (cost : 8192*q*B*κ^2≤e*K) : 8192*B*κ^2≤K := by
  have i := a₀.bp
  have k := square a₀.kp
  apply (mul_le_mul_iff_of_pos_left a₀.ep).mp
  refine le_trans ?_ cost
  have := mul_le_mul_of_nonneg_right (le_trans a₀.top h)
    (mul_nonneg (show 0≤B by grind) (le_of_lt k))
  grind

theorem allocate (cost : 8192*B*κ^2≤K) :
    ∃ T Δ : R, 128*Δ=e ∧ κ^2*T=K ∧ 8192*B≤T := by
  let T := (κ^2)⁻¹*K
  have h := square a₀.kp
  have k : κ^2*T=K := by
    unfold T
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  refine ⟨T,(128:R)⁻¹*e,?_,k,?_⟩
  · rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  apply (mul_le_mul_iff_of_pos_left h).mp
  rw [k]
  grind

theorem largeSupply (cost : 8192*q*B*κ^2≤e*K) (eq : κ^2*T=K) : 8192*q*B≤e*T := by
  apply (mul_le_mul_iff_of_pos_left (square a₀.kp)).mp
  rw [←eq] at cost
  grind

#print axioms allocate
#print axioms sufficient
#print axioms largeSupply
end EndSetup
end Optical.Taper
