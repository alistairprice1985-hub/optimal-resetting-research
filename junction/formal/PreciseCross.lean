import PreciseRadial
import PreciseEstimate
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

theorem segmentZero (K:R) (F:Table R) (x:R) :
    Witness.segment K F 0 x=F 0 (K⁻¹*x) := by
  unfold Witness.segment Witness.resize
  rw [Semiring.pow_zero,Semiring.one_mul,Semiring.one_mul]

theorem countLevel [Euclidean R] (l:0<M) (q:1≤2^p*ε) (gap:(1+ε)*M≤x)
    (bound:y≤2^136*x) (e:2^k*(x-M)≤2*(2^j*y)) :
    k≤j+p+139 := by
  have a:=High.pow_mono (show (1:R)≤2 by grind) (Nat.zero_le p)
  rw [Semiring.pow_zero] at a
  have b:=mul_le_mul_of_nonneg_left gap (show 0≤(2:R)^p by grind)
  have c:=mul_le_mul_of_nonneg_right q (le_of_lt l)
  have d:0<x-M:=by
    by_cases g:x≤M
    · have := mul_le_mul_of_nonneg_left g (show 0≤(2:R)^p by grind)
      grind
    grind
  have m:=mul_le_mul_of_nonneg_right a (le_of_lt d)
  have z:x≤2*2^p*(x-M):=by grind
  have i:=mul_le_mul_of_nonneg_left bound (High.pow_nn (show (0:R)≤2 by grind) j)
  have o:=mul_le_mul_of_nonneg_left z (High.pow_nn (show (0:R)≤2 by grind) j)
  have n:=mul_pos (Moments.power_pos (show (0:R)<2 by grind) j)
    (mul_pos (Moments.power_pos (show (0:R)<2 by grind) p) d)
  apply limitPower (R:=R)
  apply (mul_lt_mul_iff_of_pos_right d).mp
  rw [Semiring.pow_add,Semiring.pow_add]
  grind (ematch := 0)

open YLow (Jet)
variable {w₀ w₁ w₂ : R → R}
variable {U V P : R → Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}
variable (model:Physical w₀ w₁ w₂ b c d e K F T T₁ T₂ φ φ₁ φ₂ U V P)

variable [Euclidean R]
include model
theorem grow32 (hc:CompleteUnit R) (hr:0<r) (j:2*(φ₁ r+φ₂ r)=3)
    (hk:0<K) (hp:0<δ) (q:32*δ≤K*r) :
    F 0 (K⁻¹*(32*δ))≤2^136*Witness.segment K F 0 δ := by
  have i:=inv_pos_iff.mpr hk
  have z:=mul_pos i hp
  have a:=mul_le_mul_of_nonneg_left q (le_of_lt i)
  rw [←Semiring.mul_assoc K⁻¹ K r,Field.inv_mul_cancel (show K≠0 by grind),Semiring.one_mul] at a
  have b:=timesNine model hc hr j z (y:=K⁻¹*(8*δ)) (by grind) (by grind) (by grind)
  have c:=timesNine model hc hr j (x:=K⁻¹*(8*δ)) (by grind) (y:=K⁻¹*(32*δ))
    (by grind) (by grind) (by grind)
  rw [segmentZero]
  grind
#print axioms countLevel
#print axioms grow32

end Prism.Precision
