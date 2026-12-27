import RegMass
import RegDelta
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem invCmp (l : 1 ≤ x) (m : 1 ≤ y) (h : 0 ≤ a) (v : x-y ≤ a) :
    y⁻¹-x⁻¹ ≤ a := by
  have i : 0 < x := by grind
  have j : 0 < y := by grind
  have z : 1 ≤ x*y := by
    have := mul_le_mul_of_nonneg_left m (le_of_lt i)
    grind
  have := mul_le_mul_of_nonneg_right z h
  apply YLow.cancel (mul_pos i j)
  rw [show x*y*(y⁻¹-x⁻¹)=x*(y*y⁻¹)-y*(x*x⁻¹) by grind,
    Field.mul_inv_cancel (by grind),Field.mul_inv_cancel (by grind)]
  grind

namespace Segment
variable (p : Segment w L K)
noncomputable def beta (x : R) := (w (p.space x))⁻¹

theorem back (h : Reg L f) : Reg p.mass (fun x => f (p.space x)) := by
  intro e he
  obtain ⟨A,m⟩ := h e he
  refine ⟨fun x => A (p.space x),?_,?_⟩
  · intro x y a b c
    have i : Inside p.mass x := ⟨a,le_trans b c⟩
    have j : Inside p.mass y := ⟨le_trans a b,c⟩
    exact m.inc _ _ (p.spec i).1.1 (p.inc i j b) (p.spec j).1.2
  intro x y a b c
  have i : Inside p.mass x := ⟨a,le_trans b c⟩
  have j : Inside p.mass y := ⟨le_trans a b,c⟩
  exact m.diff _ _ (p.spec i).1.1 (p.inc i j b) (p.spec j).1.2

theorem betaReg : Reg p.mass p.beta := by
  intro e he
  obtain ⟨A,m⟩ := p.back p.speed.variation e he
  refine ⟨A,m.inc,?_⟩
  intro x y a b c
  obtain ⟨u,v⟩ := m.diff _ _ a b c
  have z := m.inc _ _ a b c
  have l := p.speed.floor _ (p.spec (y:=x) ⟨a,le_trans b c⟩).1
  have k := p.speed.floor _ (p.spec (y:=y) ⟨le_trans a b,c⟩).1
  have t := invCmp k l (by grind : 0 ≤ A y-A x+e) v
  unfold beta
  exact ⟨by grind,invCmp l k (by grind) (by grind)⟩

theorem betaBounds (h : Inside p.mass x) :
    0 < p.beta x ∧ 1 ≤ K*p.beta x ∧ p.beta x ≤ 1 := by
  have i := (p.spec h).1
  have l := p.speed.floor _ i
  have u := p.upper _ i
  have pos := inv_pos_iff.mpr (lt_of_lt_of_le zero_lt_one l)
  have := mul_le_mul_of_nonneg_right l (le_of_lt pos)
  have := mul_le_mul_of_nonneg_right u (le_of_lt pos)
  have := Field.mul_inv_cancel (a:=w (p.space x)) (by grind)
  unfold beta; grind

theorem betaInv (h : Inside L x) : w x*p.beta (I w x)=1 := by
  unfold beta
  rw [p.right h]
  exact Field.mul_inv_cancel (by have := p.speed.floor _ h; grind)

#print axioms betaReg
end Segment

end Short.RI
