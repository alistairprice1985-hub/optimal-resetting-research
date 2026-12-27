import DiskBlaschke
import DiskInputs
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F G : Plane R} {u τ : Nat → R} {m : Nat → R → R} {L : R}


structure RadialGrowth (F : Plane R) (Z r L : R) (k : Nat) : Prop where
  edge : ∀ x y, rad Z x y = r^2 → F x y ≤ L*(rad 0 x y)^k
  cont : ∀ x y, 0 < x → Cont F x y

def RealScale (u : Nat → R) (n : Nat) (Z a B : R) :=
  ∃ (w v r L : R) (k p : Nat) (F : Plane R),
    Count.Disk Z a w v r ∧ Interior F Z r u n ∧ RadialGrowth F Z r L k ∧
    0 < F w v ∧ L*(rad 0 w v)^k ≤ 2^p*F w v ∧ (p:R) ≤ B

theorem RealScale.bound (hc : CompleteUnit R) (band : Count.Band u n a Z)
    (h : RealScale u n Z a B) : Count.Blaschke u n Z a B := by
  obtain ⟨w,v,r,L,k,p,F,d,i,hg,fp,cost,pay⟩ := h
  have p1 := d.pos
  have p2 := d.size
  have p3 := d.radius
  have hr : 0 < r := by grind
  have right : ∀ x y, rad Z x y ≤ r^2 → 0 < x := by
    intro x y e; have := (rect hr e).1; grind
  have pos : ∀ x y, rad Z x y ≤ r^2 → 0 < (rad 0 x y)^k := by
    intro x y e
    have := right x y e
    exact Moments.power_pos (radPos (by grind)) k
  have t := ((regularRad Z r 0).pow k).inv pos
  have defl := i.deflate hr (smallBand band d) (by
    intro x y e
    have p := right x y (by grind)
    exact ((Cont.real (x:=x) (y:=y)).lower p).imp hg.cont)
  have d1 := defl.mul t
  have pw : rad Z w v ≤ r^2 := by
    have := d.anchor
    have := mul_pos (show 0 < Z by grind) p1
    unfold rad; grind
  have m := pos w v pw
  apply blaschke hc d band d1 (mul_pos fp (inv_pos_iff.mpr m)) pay
  intro x y e
  have g := pos x y (by grind)
  have b := hg.edge x y e
  have u : F x y*(rad 0 x y ^ k)⁻¹ ≤ L := by
    apply (mul_le_mul_iff_of_pos_right g).mp
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (a:=rad 0 x y ^ k) (by grind),Semiring.mul_one]; exact b
  have s := (le_mul_inv_iff_mul_le L (2^p*F w v) m).mpr cost
  rw [←Semiring.mul_assoc]
  exact le_trans u s

#print axioms RealScale.bound


end DiskProof
