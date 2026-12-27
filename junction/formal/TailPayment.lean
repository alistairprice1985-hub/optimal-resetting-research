import FixedPair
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
variable {M δ : R} {N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable {L E : R} {w₀ w₁ w₂ : R → R}
variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}


variable [Euclidean R] {G : Plane R} {f : Map R} {u : Nat → R}


variable {f₁ f₂ : Map R} {u₀ ξ : C R} {m : Nat → R → R}
variable {Q W q h α θ : R}

/-- The pointwise polynomial cost at the moving anchor is affordable.
An exponent linear in the frequency ratio suffices. -/
theorem exponentStep (hc : CompleteUnit R) (p : 0<a) (h : a≤w) :
    ∃ j:Nat,(j:R)*a≤2*w ∧ (a^2)⁻¹*w^2≤2^(2*j) := by
  obtain ⟨j,lo,hi⟩ := stepCount hc p (lt_of_lt_of_le p h)
  have e (i:Nat) : (i:R)+1≤2^i := by
    induction i with
    | zero => rw [Semiring.natCast_zero,Semiring.pow_zero];grind
    | succ i ih =>
      rw [Semiring.natCast_succ,Semiring.pow_succ]
      have := Moments.cast_nn (R:=R) i
      grind
  refine ⟨j,by grind,?_⟩
  have x := mul_le_mul_of_nonneg_right (e j) (le_of_lt p)
  have y := powWeak (show 0≤w by grind) (show w≤2^j*a by grind) 2
  apply (mul_le_mul_iff_of_pos_left (square p)).mp
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show a^2≠0 by have := square p;grind),
      Semiring.one_mul,Nat.mul_comm 2 j,←Moments.pow_mul_exp]
  rw [Moments.pow_mul_base] at y
  exact le_trans y (by grind)

def tailBits (k j:Nat) := 10*(k*2)+(12*k+6)+(2*j)*(k*2+4)

theorem stepCost (p : 0<a) (h : a≤w) (hi : (j:R)*a≤2*w) :
    ((tailBits 105 j:R))*a≤5000*w := by
  change (((2100+1266+(2*j)*214:Nat):R))*a≤5000*w
  rw [Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_mul,
    show ((2100+1266:Nat):R)=3366 from Semiring.natCast_eq_ofNat 3366,
    show ((214:Nat):R)=214 from Semiring.natCast_eq_ofNat 214,
    show ((2:Nat):R)=2 from Semiring.natCast_eq_ofNat 2]
  grind

theorem payTail (xp : 0≤x) (yp : 0≤y) (fp : 0≤B) (hi : x*y≤2^(2*j))
    (v : L^2≤2^(12*k+6)*(x*y)^4*B) :
    2^(10*(k*2))*x^(k*2)*L^2*y^(k*2) ≤ 2^(tailBits k j)*B := by
  have u := High.pow_nn (mul_nonneg xp yp) (k*2)
  have t := mul_le_mul_of_nonneg_left v u
  have h : (x*y)^(k*2)*L^2 ≤ 2^(12*k+6)*2^((2*j)*(k*2+4))*B := by
    have q := powWeak (mul_nonneg xp yp) hi (k*2+4)
    rw [Semiring.pow_add,Moments.pow_mul_exp] at q
    have := mul_le_mul_of_nonneg_right q (mul_nonneg
      (le_of_lt (power_pos (show (0:R)<2 by grind) (12*k+6))) fp)
    grind
  have z := mul_le_mul_of_nonneg_left h
    (le_of_lt (power_pos (show (0:R)<2 by grind) (10*(k*2))))
  rw [Moments.pow_mul_base] at z
  unfold tailBits
  rw [Semiring.pow_add,Semiring.pow_add]
  grind

#print axioms exponentStep
#print axioms stepCost
#print axioms payTail

end Horizon
end Prism
