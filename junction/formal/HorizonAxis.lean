import DiskGate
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

theorem segmentRoots (l : Selection F K b 0 a n τ μ) (hk : 0<K) :
    Roots (Stationary (Witness.segment K F)) n (a^2) (fun i => K*τ i) := by
  refine ⟨?_,fun i j h q => mul_le_mul_of_nonneg_left (l.root.mono i j h q) (le_of_lt hk),?_⟩
  · intro i h
    refine ⟨mul_pos hk (l.root.range i h).1,?_⟩
    rw [←l.scale i h]
    exact powWeak (le_of_lt (l.pos i h)) (l.band i h).2 _
  intro i j h u e
  have eq : τ i=τ j := by
    have m := congrArg (fun x => K⁻¹*x) e
    dsimp only at m
    rw [←Semiring.mul_assoc,←Semiring.mul_assoc,Field.inv_mul_cancel (by grind)] at m
    grind
  have w := l.root.vanish i j h u eq
  unfold Stationary at *
  unfold Witness.segment Witness.resize
  rw [←Semiring.mul_assoc K⁻¹ K,Field.inv_mul_cancel (by grind),Semiring.one_mul,Semiring.one_mul,w]
  grind

variable [Euclidean R] {f : Map R} {q : Model R}

theorem axis (a : Bridge.Path q f F n K) (hk : 0<K) (pm : 0<M)
    (eq : Z^2=K*r) (px : 0<x) :
    M^2*sq (Bridge.H Z M f) x 0 = Z^4*(Witness.segment K F 1 (x^2))^2 := by
  have h : x^2=K*(K⁻¹*x^2) := by
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)]; grind
  rw [a.realValue hk pm eq px h]
  have z : Z^2*K⁻¹=r := by
    rw [eq,show K*r*K⁻¹=r*(K*K⁻¹) by grind,Field.mul_inv_cancel (by grind)]
    grind
  unfold Witness.segment Witness.resize
  rw [←z,Semiring.pow_succ K⁻¹ 0,Semiring.pow_zero]
  grind

theorem upperRatio (ht : 0<t) (ha : 2*a=t) (hz : 0<Z) (h : Z<(k:R)*t) :
    Z^8 ≤ 2^(8*(k+1))*(a^2)^4 := by
  have e := mul_le_mul_of_nonneg_right (powLinear (R:=R) k) (le_of_lt ht)
  have p := powWeak (le_of_lt hz) (show Z≤2^(k+1)*a by
    rw [Semiring.pow_succ]; rw [←ha] at h e; grind) 8
  rw [Moments.pow_mul_base,Moments.pow_mul_exp,Nat.mul_comm (k+1) 8] at p
  grind

theorem limitPower (h : (2:R)^i < 2^j) : i≤j := by
  by_cases e : i≤j
  · exact e
  have := High.pow_mono (show (1:R)≤2 by grind) (show j≤i by omega)
  grind

theorem axisCount (hp : 0<δ) (hz : 0<Z) (pm : 0<M)
    (bound : Z^8 ≤ 2^(8*(k+1))*δ^4)
    (anchor : M^2 < 4*2^j*Z^4*x^2)
    (up : 2^i*δ^2*x^2 ≤ 16*B^2) (nb : 0≤B)
    (cost : δ*B ≤ 2^p*Z^2*M) :
    i ≤ j+2*p+6+8*(k+1) := by
  have pa : 0<δ*δ := mul_pos hp hp
  have a := mul_lt_mul_of_pos_left anchor (mul_pos
    (Moments.power_pos (show (0:R)<2 by grind) i) (Moments.power_pos hp 4))
  have b := mul_le_mul_of_nonneg_left up (show 0≤4*2^j*Z^4*δ^2 by
    have := mul_pos (mul_pos (Moments.power_pos (show (0:R)<2 by grind) j)
      (Moments.power_pos hz 4)) (square hp); grind)
  have c := powWeak (mul_nonneg (le_of_lt hp) nb) cost 2
  have d := mul_le_mul_of_nonneg_left c (show 0≤64*2^j*Z^4 by
    have := mul_pos (Moments.power_pos (show (0:R)<2 by grind) j)
      (Moments.power_pos hz 4); grind)
  have g := mul_le_mul_of_nonneg_right bound (show 0≤64*2^j*(2^p)^2*M^2 by
    have := mul_pos (mul_pos (Moments.power_pos (show (0:R)<2 by grind) j)
      (square (Moments.power_pos (show (0:R)<2 by grind) p))) (square pm)
    grind)
  apply limitPower (R:=R)
  apply (mul_lt_mul_iff_of_pos_right (mul_pos (Moments.power_pos hp 4) (square pm))).mp
  rw [Semiring.pow_add,Semiring.pow_add,Semiring.pow_add,Nat.mul_comm 2 p,←Moments.pow_mul_exp]
  grind

end Horizon
end Prism
