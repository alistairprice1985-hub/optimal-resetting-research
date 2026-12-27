import CorrectCompact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Lim
variable {a b c x : R} {f g h : Nat → R}
theorem inv (p : Lim f a) (i : 0<a) : Lim (fun j => (f j)⁻¹) a⁻¹ :=
  p.apply p (DiskProof.Cont.real.inv i)
theorem pow (p : Lim f a) (n : Nat) : Lim (fun j => (f j)^n) (a^n) := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact const _
  | succ n ih => simp only [Semiring.pow_succ]; exact ih.mul p
theorem sandwich (p : Lim f a) (q : Lim g a) (j : Late (fun i => f i≤h i ∧ h i≤g i)) :
    Lim h a := by
  intro d k
  apply (((p d k).and (q d k)).and j).imp
  intro i t
  unfold DiskProof.Close at *
  grind
theorem replace (p : Lim f a) (j : Late (fun i => f i=g i)) (k : a=b) : Lim g b := by
  subst b
  exact p.sandwich p (j.imp fun i t => by grind)
theorem ratio (p : Lim f a) (q : Lim g b) (i : 0<a)
    (e : Late (fun j => f j*h j=g j)) (l : a*c=b) : Lim h c := by
  apply ((p.inv i).mul q).replace
  · apply ((p.low i).and e).imp
    rintro j ⟨z,k⟩
    rw [←k,←Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.one_mul]
  rw [←l,←Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.one_mul]
theorem root (p : Lim (fun i => (f i)^2) (a^2)) (i : 0<a) (s : ∀ j, 0≤f j) : Lim f a := by
  intro d k
  apply (p _ (mul_pos i k)).imp
  intro j t
  have l : 0<f j+a := by have := s j;grind
  have := mul_nonneg (s j) (le_of_lt k)
  unfold DiskProof.Close at *
  constructor <;> apply (mul_lt_mul_iff_of_pos_left l).mp <;> grind
#print axioms ratio
end Lim
end Correct
