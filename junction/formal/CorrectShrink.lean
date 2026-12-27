import CorrectScale
import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem treeSequence (hc : CompleteUnit R) (P : Tree R → Prop)
    (s : ∀ h : R, 0<h → ∃ f : Tree R, f.e<h ∧ P f) :
    ∃ f : Nat → Tree R, Lim (fun i => (f i).e) 0 ∧ ∀ i, P (f i) := by
  have u (i : Nat) : ∃ f : Tree R, ((i:R)+1)*f.e<1 ∧ P f := by
    have hp : 0<(i:R)+1 := by have := Moments.cast_nn (R:=R) i;grind
    obtain ⟨t,h⟩ := divide hp 1
    have tp : 0<t := (mul_lt_mul_iff_of_pos_left hp).mp (by grind)
    obtain ⟨f,v,q⟩ := s t tp
    exact ⟨f,by have := (mul_lt_mul_iff_of_pos_left hp).mpr v;grind,q⟩
  let f := fun i => Classical.choose (u i)
  have r (i : Nat) : ((i:R)+1)*(f i).e<1 ∧ P (f i) := Classical.choose_spec (u i)
  refine ⟨f,?_,fun i => (r i).2⟩
  intro d hd
  obtain ⟨n,h,_⟩ := DiskProof.stepCount hc hd zero_lt_one
  refine ⟨n,?_⟩
  intro i k
  have l : (n:R)≤(i:R) := by
    induction k with
    | refl => exact le_refl _
    | step k ih => rw [Semiring.natCast_succ];grind
  have y : 0<(i:R)+1 := by have := Moments.cast_nn (R:=R) i;grind
  have := mul_le_mul_of_nonneg_right l (le_of_lt hd)
  have z : (f i).e<d := (mul_lt_mul_iff_of_pos_left y).mp (by have := (r i).1;grind)
  unfold DiskProof.Close
  have := (f i).ep
  grind
#print axioms treeSequence
end Correct
