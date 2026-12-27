import BarrierCapHit
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
theorem comparison (h : 0<ε) (u : ε≤1) (p : 0<M)
    (v : 0<y) (w : 0<x) (a : x≤2*z) (b : 2*y≤5*z)
    (gx : 0≤A) (gy : 0≤B) (gz : 0≤K)
    (fx : 0≤1-x*A) (fy : 0≤1-y*B) (fz : 0≤1-z*K)
    (rel : A=M*(1-x*A)) (gt : (1+ε)*M*(1-y*B)≤B)
    (mn : M*(1-z*K)≤K) (inc : z*K≤x*A) (t : 0≤L)
    (s : L*(B-M*(1-y*B))≤K+M*(1-z*K)) : L*ε≤14 := by
  have l := mul_nonneg (le_of_lt w) gx
  have r := mul_nonneg (le_of_lt v) gy
  have i : A≤M := by have := mul_nonneg (le_of_lt p) l;grind
  have j : K≤2*M := by
    have c := mul_le_mul_of_nonneg_right a gz
    have d := mul_le_mul_of_nonneg_left i (le_of_lt w)
    apply (mul_le_mul_iff_of_pos_left w).mp;grind
  have lower : ε*M ≤ (1+2*M*y)*(B-M*(1-y*B)) := by
    have q : 0≤B-M*(1-y*B) := by
      have := mul_nonneg (le_of_lt (mul_pos h p)) fy
      grind
    have := mul_nonneg (mul_nonneg (mul_nonneg (show 0≤1-ε by grind) (le_of_lt p)) (le_of_lt v)) q
    have i₀ := mul_le_mul_of_nonneg_left gt (le_of_lt (mul_pos p v))
    grind
  have upper : (1+2*M*y)*(K+M*(1-z*K))≤14*M := by
    have c := mul_le_mul_of_nonneg_right b (mul_nonneg (le_of_lt p) gz)
    have k := mul_le_mul_of_nonneg_left inc (le_of_lt p)
    have t := mul_le_mul_of_nonneg_left fx (le_of_lt p)
    have := mul_le_mul_of_nonneg_left mn (le_of_lt (mul_pos p v))
    grind
  have r' := mul_le_mul_of_nonneg_left lower t
  have s' := mul_le_mul_of_nonneg_left s (show 0≤1+2*M*y by have := mul_pos p v;grind)
  apply (mul_le_mul_iff_of_pos_right p).mp
  grind
end BarrierCap
