import GrowthBand
import TaperGrow
import DiskPartition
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

def axis (d y : R) := plusY y*(d*lessY y)⁻¹

structure Axis (d y x : R) : Prop where
  dp : 0<d
  l : -1<y
  r : y<1
  range : 1<x
  project : x*d*(1-y)=1+y

theorem axisExists (u : 0<d) (v : 1<x) : ∃ y, Axis d y x := by
  have p:=mul_pos (show 0<x by grind) u
  obtain ⟨y,k⟩ : ∃ y,(x*d+1)*y=x*d-1 := by
    refine ⟨(x*d+1)⁻¹*(x*d-1),?_⟩
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have t : 0<x*d+1 := by grind
  exact ⟨y,u,(mul_lt_mul_iff_of_pos_left t).mp (by grind),
    (mul_lt_mul_iff_of_pos_left t).mp (by grind),v,by grind⟩

theorem insideAxis (u : 0<d) (v : band d n y) : Axis d y (axis d y) := by
  have p:=mul_pos u (show 0<lessY y by unfold lessY; have :=v.2.1; grind)
  have w : axis d y*(d*lessY y)=plusY y := by
    unfold axis
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have z:=v.2.2.1
  refine ⟨u,v.1,v.2.1,(mul_lt_mul_iff_of_pos_right p).mp (by grind),?_⟩
  unfold plusY lessY at w;grind

namespace Axis
variable (a₀ : Axis d y x)
include a₀
theorem left : 0<plusY y := by unfold plusY;have := a₀.l;grind
theorem right : 0<lessY y := by unfold lessY;have := a₀.r;grind
theorem split : x*(d*lessY y)=plusY y := by
  unfold plusY lessY;rw [←Semiring.mul_assoc,a₀.project]
theorem identify : axis d y=x := by
  have j:=mul_pos a₀.dp a₀.right
  unfold axis
  rw [←a₀.split,Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.mul_one]

theorem turn : x*skew d y=1 := by
  have p:=a₀.left
  unfold skew
  rw [←Semiring.mul_assoc,a₀.split,Field.mul_inv_cancel (by grind)]


theorem eq (e : B*t*d^2=1) : B*rate t d y=x^2-1 := by
  have a := a₀.right
  have v:=rateId a t d
  rw [←a₀.split] at v
  suffices w : lessY y*lessY y*(B*rate t d y)=lessY y*lessY y*(x^2-1) from
    le_antisymm ((mul_le_mul_iff_of_pos_left (mul_pos a a)).mp (by rw [w];exact le_refl _))
      ((mul_le_mul_iff_of_pos_left (mul_pos a a)).mp (by rw [w];exact le_refl _))
  have i :=congrArg (fun t => B*t) v
  have j :=congrArg (fun t => t*((x^2-1)*(lessY y)^2)) e
  dsimp only at i j;grind

theorem positive (e : B*t*d^2=1) (l : 0<B) : 0<rate t d y := by
  have :=mul_lt_mul_of_pos_left a₀.range (show 0<x by have := a₀.range;grind)
  apply (mul_lt_mul_iff_of_pos_left l).mp
  rw [a₀.eq e,Semiring.mul_zero]
  have :=a₀.range;grind

theorem bandIff : band d n y ↔ d*x≤10000*(n:R) := by
  have j:=a₀.split
  have i:=a₀.right
  have k:=mul_lt_mul_of_pos_right a₀.range (mul_pos a₀.dp i)
  have u:=a₀.l
  have v:=a₀.r
  have e :(d*x*lessY y≤10000*(n:R)*lessY y) ↔ d*x≤10000*(n:R) :=
    mul_le_mul_iff_of_pos_right i
  unfold band
  rw [←e]
  grind
end Axis

#print axioms Axis.eq

end Optical.Taper
