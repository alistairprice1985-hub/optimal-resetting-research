import FixedLink
import FixedAltitude
import BridgeDetection
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F G : Plane R} {u τ : Nat → R} {m : Nat → R → R} {L : R}


variable [Euclidean R] {f : Map R}


/-- Transfer a relative bound at scale a to polynomial growth on a disk. -/
theorem fixedEdge {v : C R}
    (h : mag v ≤ (256*mag (C.mk x y)*mag (C.mk x y)*(a^2)⁻¹)^k*L) :
    sqn v ≤ (2^(8*(k*2))*((a^2)⁻¹)^(k*2)*L^2)*(rad 0 x y)^(k*2) := by
  have g : 256*mag (C.mk x y)*mag (C.mk x y)*(a^2)⁻¹ =
      (2^8*(a^2)⁻¹)*(rad 0 x y) := by
    have p := magSq (C.mk x y)
    unfold rad; dsimp only at p; grind
  rw [g] at h
  have t := powWeak (magNN v) h 2
  rw [magSq,Moments.pow_mul_base,Moments.pow_mul_exp,Moments.pow_mul_base,
      Moments.pow_mul_base,Moments.pow_mul_exp] at t
  unfold sqn
  exact le_trans t (by grind)

theorem fixedAnchor (ha : 0<a) (k : Nat) (L : R) :
    (2^(8*(k*2))*((a^2)⁻¹)^(k*2)*L^2)*(rad 0 a 0)^(k*2) ≤
      2^(8*(k*2))*L^2 := by
  have equ : (rad 0 a 0)=a^2 := by unfold rad; grind
  have q : ((a^2)⁻¹)^(k*2)*(rad 0 a 0)^(k*2)=1 := by
    have := square ha
    rw [←Moments.pow_mul_base,equ,Field.inv_mul_cancel (by grind),Semiring.one_pow]
  have v := congrArg (fun t => 2^(8*(k*2))*L^2*t) q
  dsimp only at v; grind

#print axioms fixedEdge
#print axioms fixedAnchor

end Bridge
