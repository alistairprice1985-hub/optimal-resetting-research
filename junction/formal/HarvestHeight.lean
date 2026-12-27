import GrowthData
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

theorem height (k : Nat) : ∃ H:R, 1≤H ∧ 128*(H-1)=(k:R) := by
  have p := cast_nn (R:=R) k
  obtain ⟨u,v⟩ : ∃ u:R, 128*u=1 := ⟨_,Field.mul_inv_cancel (by grind)⟩
  have pos : 0≤u := by grind
  have := mul_nonneg p pos
  have := congrArg (fun x:R => (k:R)*x) v
  exact ⟨1+(k:R)*u,by grind,by grind⟩

variable (exp : Switch.BM.Exponential E)
include exp

theorem times (x : R) (n : Nat) : E x^n=E ((n:R)*x) := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.natCast_zero,Semiring.zero_mul,exp.zero]
  | succ n ih =>
    rw [Semiring.pow_succ,ih,←exp.add,Semiring.natCast_succ,show ((n:R)+1)*x=(n:R)*x+x by grind]

theorem bound (v : 2*x≤(k:R)) : E x≤(2:R)^k := by
  obtain ⟨u,j⟩ : ∃ u:R, 2*u=1 := ⟨_,Field.mul_inv_cancel (by grind)⟩
  have w : E u≤2 := by
    have i := mul_le_mul_of_nonneg_left (exp.lower (-u)) (le_of_lt (exp.pos u))
    rw [←exp.add,show u+ -u=0 by grind,exp.zero] at i
    have := congrArg (fun y:R => E u*y) j; grind
  have z := pow_le (exp.pos u) w k
  rw [times exp] at z
  have l : 1≤E ((k:R)*u-x) := by
    have := congrArg (fun y:R => (k:R)*y) j
    have := exp.lower ((k:R)*u-x); grind
  have q := mul_le_mul_of_nonneg_left l (le_of_lt (exp.pos x))
  rw [Semiring.mul_one,←exp.add,show x+((k:R)*u-x)=(k:R)*u by grind] at q
  exact le_trans q z

theorem evaluate (j : 128*(H-1)=(k:R)) (x : 2≤X) (r : k=0 ∨ (2:R)^k≤X) :
    E (H/4)≤X := by
  have q : 4*(H/4)=H := by
    rw [Field.div_eq_mul_inv,show 4*(H*(4:R)⁻¹)=H*(4*4⁻¹) by grind,
      Field.mul_inv_cancel (show (4:R)≠0 by grind), Semiring.mul_one]
  by_cases l : k=0
  · rw [l,Semiring.natCast_zero] at j
    apply le_trans (bound exp (k:=1) (by grind)); grind
  have z : 1≤(k:R) := by
    obtain ⟨n,g⟩ : ∃ n, k=n+1 := ⟨k-1,by omega⟩
    rw [g,Semiring.natCast_succ]; have := cast_nn (R:=R) n; grind
  exact le_trans (bound exp (by grind : 2*(H/4)≤(k:R))) (r.resolve_left l)

theorem powers (a : 1≤H) (j : 128*(H-1)=(k:R)) :
    (H^3)^16≤(2:R)^k ∧ E (H/4)^16≤256*(2:R)^k := by
  have w : H≤E (H-1) := by have := exp.lower (H-1);grind
  have u := pow_le (show 0<H by grind) w 48
  rw [times exp] at u
  have p := le_trans u (bound exp (k:=k) (by grind))
  refine ⟨by grind,?_⟩
  have q : 4*(H/4)=H := by
    rw [Field.div_eq_mul_inv,show 4*(H*(4:R)⁻¹)=H*(4*4⁻¹) by grind,
      Field.mul_inv_cancel (show (4:R)≠0 by grind), Semiring.mul_one]
  rw [times exp]
  have f := bound exp (k:=8+k) (x:=((16:Nat):R)*(H/4)) (by rw [Semiring.natCast_add]; grind)
  rw [Semiring.pow_add,show (2:R)^8=256 by grind] at f; exact f

#print axioms powers
end Harvest
end Optical.Taper
