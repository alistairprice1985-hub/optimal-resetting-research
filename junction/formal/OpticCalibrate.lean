import OpticConserve
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Correct.Barrier
variable {q : R} {E : R → R}
theorem antiInv (i : 0<a) (e : a≤b) : b⁻¹≤a⁻¹ := by
  have j := lt_of_lt_of_le i e
  apply (mul_le_mul_iff_of_pos_right i).mp
  rw [Field.inv_mul_cancel (by grind)]
  have h := mul_le_mul_of_nonneg_left e (le_of_lt (inv_pos_iff.mpr j))
  rw [Field.inv_mul_cancel (by grind)] at h
  exact h
theorem Anchor.timed (p : Anchor a q l b) (hc : CompleteUnit R)
    (m : -1≤512*(t*q) ∧ 512*(t*q)≤1) (h : 1≤t) (e : Switch.BM.Exponential E) :
    let σ := fun x => (reciprocal l b (curve a q) x)⁻¹
    let L := dist a q t
    Reg L σ ∧ (∀ x,Inside L x → 0<σ x) ∧ E (-2*I σ L)=t⁻¹ := by
  intro σ L
  have j := p.profile hc m h
  have u := p.endState m h
  have len : 0≤L := j.len
  have i (x : R) (r : Inside L x) : 0<reciprocal l b (curve a q) x :=
    recPos p.lp u.lp p.bp r.1 r.2
  have pos (x : R) (r : Inside L x) : 0<σ x := inv_pos_iff.mpr (i x r)
  have g : Reg L σ := by
    apply ofBV
    refine ⟨fun x => -σ x,?_⟩
    intro x y a0 a1 a2
    have s : σ y≤σ x := antiInv (i x ⟨a0,le_trans a1 a2⟩)
      (riseOpen hc j.deriv a0 a1 a2 (by
        intro z v w
        have := (j.pos z (by grind) (by unfold L at *;grind)).2
        grind))
    grind
  refine ⟨g,pos,?_⟩
  have k := ((Pr.primitive g hc).scale hc 2).minus (Pr.const hc (2*I σ L)) hc
  have z := expInt hc e k (by intro x r;have := pos x r;grind)
  have y := j.conserve (a:=4*(a*t⁻¹)) hc z (by
    change 4*(a*t⁻¹)*reciprocal l b (curve a q) L=E (2*I σ L-2*I σ L)*_
    rw [show 2*I σ L-2*I σ L=0 by grind,e.zero];have := u.identity;unfold L;grind)
  rw [g.zero hc len,show (2:R)*0-2*I σ L= -2*I σ L by grind] at y
  have z1 : 0<1+l := by have := p.lp;grind
  have r := congrArg (fun x => t⁻¹*x) p.identity
  dsimp only at r
  apply cancelRight (square z1)
  unfold reciprocal Optical.slope at y
  grind
#print axioms Anchor.timed
end Optical
