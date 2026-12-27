import CorrectTree
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace View
variable {f : Tree R} (a : View f)
theorem _root_.Correct.Tree.ep4 (f : Tree R) : 0<f.e^4 := by
  have t := mul_pos f.ep f.ep
  have := mul_pos t t
  grind
theorem moment : a.p=a.m.model.loss 0*a.m.model.mass⁻¹ := rfl
theorem mass : a.ell=f.e^4*a.m.model.mass := rfl

theorem momentBound :
    24*a.p+(4*a.ell-3*f.scaled)^2 ≤ 9*f.scaled^2 := by
  obtain ⟨_,_,k₀,b⟩ := a.m.geometry
  have j := Geo.upper f.left.complete k₀ b
  have q := GreenArm.mp a.m
  have t : a.m.model.loss 0=a.p*a.m.model.mass := by
    rw [a.moment,Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  rw [t] at j
  conv at j => rhs; lhs; rhs; rw [f.length]
  have h := mul_le_mul_of_nonneg_left j (le_of_lt (mul_pos f.ep4 f.ep4))
  rw [show f.e^4*f.e^4=f.e^8 by grind,
    show f.e^8*(3*f.K*(a.p*a.m.model.mass))=(f.K*f.e^8)*(3*a.p*a.m.model.mass) by grind,
    show f.e^8*(3*f.K*a.m.model.mass^2*(f.e^4*f.scaled)-2*a.m.model.mass^3)=
      (f.K*f.e^8)*(3*a.m.model.mass^2*(f.e^4*f.scaled))-2*f.e^8*a.m.model.mass^3 by grind,
    f.contrast] at h
  rw [a.mass]
  apply YLow.cancel q
  grind

theorem split : 1+(2*f.b-1)^2 ≤ 12*a.A 1 := by
  have := a.lens.am
  have := f.split
  have v := a.lens.am
  rw [show f.c=1-f.b by have := f.split;grind] at v
  grind

theorem etaBounds : f.b*f.c ≤ a.eta ∧ a.eta≤1 := by
  have bp := f.bp
  have cp := f.cp
  have s := f.split
  have k := mul_le_mul_of_nonneg_left (show f.c≤1 by grind) (le_of_lt bp)
  unfold eta
  rcases a.lens.side with i|i
  · rw [i]
    have q : (1:R)⁻¹=1 := by have := Field.inv_mul_cancel (a:=(1:R)) (by grind);grind
    rw [q];grind
  rw [i,Semiring.mul_assoc,Field.mul_inv_cancel (nz cp)]
  grind

theorem norm : Raw.coeff f.b f.c a.k a.m * (a.eta*a.ell) = f.e^4 := by
  have i := Field.inv_mul_cancel (nz (mul_pos f.bp f.cp))
  have j := Field.inv_mul_cancel (nz a.lens.part.kp)
  have k := Field.inv_mul_cancel (nz (GreenArm.mp a.m))
  unfold Raw.coeff Raw.unit eta ell
  rw [show (f.b*f.c)⁻¹*a.m.model.mass⁻¹*a.k*(f.b*f.c*a.k⁻¹*(f.e^4*a.m.model.mass))=
    ((f.b*f.c)⁻¹*(f.b*f.c))*(a.k⁻¹*a.k)*(a.m.model.mass⁻¹*a.m.model.mass)*f.e^4 by grind,i,j,k]
  grind

theorem slope (hc : CompleteUnit R) (p : 1 ≤ 8*(f.b*f.c)) {D : R}
    (d : 3*D=f.b-24*(a.p-a.A 1)) :
    D ≤ Raw.unit f.b f.c*((a.X 0).d-a.p*(a.X 0).v) := by
  have j := mul_le_mul_of_nonneg_left (show (a.X 0).v ≤ 8*(f.b*f.c) from le_trans a.lens.j p)
    (show 0≤a.p-a.A 1 by have := a.gap hc;grind)
  have u := a.lens.slope
  have z := mul_pos f.bp f.cp
  have e := congrArg (fun x => x*(f.b*f.c)) d
  dsimp only at e
  apply YLow.cancel z
  unfold Raw.unit
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (nz z)]
  grind
#print axioms slope
#print axioms momentBound
end View
end Correct
