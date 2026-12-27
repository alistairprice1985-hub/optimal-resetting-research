import CorrectConstant
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {H D B g k v : R}
def score (H D B k v : R) := k*v^2*B*(H-D*v)^2

theorem brackets (hp : 0 < H) (dp : 0 < D) (gp : 0 < g)
    (super : 64*D^2*g < k*B*H^4) :
    ∃ u v, 0 < u ∧ u < v ∧ D*v < H ∧ 2*D*v=H ∧
      score H D B k u < 4*g ∧ 4*g < score H D B k v := by
  let v := (2*D)⁻¹*H
  have h : 0 < 2*D := by grind
  have vp : 0 < v := mul_pos (inv_pos_iff.mpr h) hp
  have eq : 2*D*v=H := by
    unfold v; rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)]; grind
  have cont : DiskProof.Cont (fun x _ => score H D B k x) 0 0 :=
    (((DiskProof.Cont.const k).mul DiskProof.Cont.real.sq).mul (DiskProof.Cont.const B)).mul
      ((DiskProof.Cont.const H).sub ((DiskProof.Cont.const D).mul DiskProof.Cont.real)).sq
  obtain ⟨d,p,a⟩ := cont.upper (a:=4*g) (by unfold score;grind)
  obtain ⟨u,l,i,j⟩ := smaller p vp
  refine ⟨u,v,l,j,by grind,eq,a u 0 ⟨by grind,by grind⟩ ⟨by grind,by grind⟩,?_⟩
  apply (mul_lt_mul_iff_of_pos_left (show 0<16*D^2 by have := mul_pos dp dp;grind)).mp
  unfold score
  have z : 16*D^2*(k*v^2*B*(H-D*v)^2)=k*B*(2*D*v)^4 := by
    rw [show H-D*v=D*v by grind]; grind
  rw [z,eq]
  grind

/-- x denotes the inverse square root of the low scale rate. -/
def low (B v x : R) := B*x^2-v⁻¹*x

theorem lowId (vp : 0 < v) (x B : R) :
    4*v^2*B*low B v x+1=(2*v*B*x-1)^2 := by
  have := Field.mul_inv_cancel (a:=v) (by grind)
  unfold low; grind

theorem highId (H D g v z : R) :
    4*g*(-peak H D g z v)+(H-D*v)^2=(2*g*z-(H-D*v))^2 := by
  unfold peak; grind

theorem targets (vp : 0 < v) (bp : 0 < B) (gp : 0 < g) (t : D*v < H) :
    ∃ x z, 0 < x ∧ 0 < z ∧ 2*v*B*x=1 ∧ 2*g*z=H-D*v := by
  have a : 0 < 2*v*B := by have := mul_pos vp bp;grind
  have b : 0 < 2*g := by grind
  refine ⟨(2*v*B)⁻¹,(2*g)⁻¹*(H-D*v),inv_pos_iff.mpr a,
    mul_pos (inv_pos_iff.mpr b) (by grind), Field.mul_inv_cancel (by grind),?_⟩
  rw [←Semiring.mul_assoc, Field.mul_inv_cancel (by grind)];grind
#print axioms brackets
#print axioms targets
end Correct
