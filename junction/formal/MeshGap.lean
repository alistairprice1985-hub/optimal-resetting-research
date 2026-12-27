import SpecFirst
import BridgePartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

namespace Segment
variable (p : Segment w L K) {A : R}
noncomputable def densityMass (_p : Segment w L K) (a b : R) := K⁻¹*(I w b-I w a)
theorem massScale (a b : R) : K*p.densityMass a b=I w b-I w a := by
  unfold densityMass
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by have := p.bound; grind),Semiring.one_mul]

theorem cellBounds (l : 0≤a) (h : a<b) (j : b≤L) :
    0<p.densityMass a b ∧ p.densityMass a b≤b-a := by
  have r := p.run ⟨l,le_trans (le_of_lt h) j⟩ ⟨le_trans l (le_of_lt h),j⟩ (le_of_lt h)
  unfold densityMass
  refine ⟨mul_pos (inv_pos_iff.mpr p.bound) (by grind),?_⟩
  apply (mul_le_mul_iff_of_pos_left p.bound).mp
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by have := p.bound; grind),Semiring.one_mul]
  grind

theorem flatTail (i : Inside L x) :
    let X : Test L := ⟨_,ofBV (stepBV L x)⟩
    p.A X X=K*p.densityMass x L ∧
    ∀ t, 0≤t → t≤x → (p.tail X).val t=p.A X X := by
  let X : Test L := ⟨_,ofBV (stepBV L x)⟩
  have l : p.A X X=p.A X one := by
    unfold A J
    apply (jm p.speed.variation _ _).equalI (jm p.speed.variation _ _) p.complete
      (endpoint (le_of_lt p.len))
    intro t _
    change w t*stepAt x t*stepAt x t=w t*stepAt x t*1
    unfold stepAt; split <;> grind
  have k : p.A X one=(p.tail one).val x := p.stepPair _ i
  constructor
  · change p.A X X=_
    rw [l,k,p.massScale]
    change J w one one L-J w one one x=_
    rw [massIdentity]
  intro t a b
  have j := (p.tailD X).flat p.complete (le_refl 0) a (le_trans b i.2)
    (by intro y _ v; change -(w y*stepAt x y)=0; unfold stepAt; split <;> grind)
  rw [p.tailL] at j
  exact j.symm.trans l.symm

theorem testBound (i : Inside L x) :
    let X : Test L := ⟨_,ofBV (stepBV L x)⟩
    x*(p.A X X)^2≤p.B X X := by
  let X : Test L := ⟨_,ofBV (stepBV L x)⟩
  have q := (p.flatTail i).2
  have d := jd p.complete (regularC 1) (p.tail X) (p.tail X)
  have z := d.increment (x:=(p.A X X)^2) (y:=(p.A X X)^2)
    p.complete (le_refl _) i.1 i.2 (by
      intro t a b
      have j : (p.tail X).val t=p.A X X := q _ a b
      unfold mult; rw [j]; grind)
  rw [jzero p.complete (regularC 1) (le_of_lt p.len)] at z
  have := rise p.complete d i.1 i.2 (le_refl _) (by
    intro t _ _; have := sq_nonneg (a:=(p.tail X).val t); unfold mult; grind)
  change x*(p.A X X)^2 ≤ p.B X X
  unfold B
  grind

theorem tailArea (h : 1≤A^2*p.poles 0) (a : 0≤x) (j : x<L) :
    x*p.densityMass x L≤A^2 := by
  have i : Inside L x := ⟨a,le_of_lt j⟩
  let X : Test L := ⟨_,ofBV (stepBV L x)⟩
  have k : p.A X X=K*p.densityMass x L := (p.flatTail i).1
  have u : 0<p.A X X := by rw [k]; exact mul_pos p.bound (p.cellBounds a j (le_refl _)).1
  have r : x*p.A X X≤p.tau 0 := by
    have w := (p.tauBest 0).bound X (fun _ y => False.elim y)
    have v : x*(p.A X X)^2≤p.B X X := p.testBound i
    apply (mul_le_mul_iff_of_pos_right u).mp
    grind
  have w : p.tau 0≤A^2*K := by
    have := mul_le_mul_of_nonneg_right h (le_of_lt (p.tauPos 0))
    rw [Semiring.mul_assoc (A^2),p.poleTau] at this
    grind
  apply (mul_le_mul_iff_of_pos_right p.bound).mp
  rw [k] at r
  grind

#print axioms tailArea
end Segment

end Short.RI
