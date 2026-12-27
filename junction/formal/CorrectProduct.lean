import CorrectCon
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Taylor Moments
variable {a b : Nat → R} {r x y : R} {m n : Nat}
theorem productInf (p : ∀ i, 0 ≤ a i) (q : ∀ i, 0 ≤ b i) (u : High.Sum a x)
    (v : High.Sum b y) : High.Sum (con a b) (x*y) := by
  have l : 0 ≤ x := u.1 0
  have k : 0 ≤ y := v.1 0
  constructor
  · intro n
    exact le_trans (boundsC p q n n).2 (YLow.product
      (Count.sum_nn (fun i _ => p i)) (Count.sum_nn (fun i _ => q i)) (u.1 n) (v.1 n))
  intro z t
  have zp : 0 ≤ z := t 0
  by_cases c : x=0
  · rw [c];grind
  apply High.mulSup v.2 (show 0 < x by grind)
  intro n
  have h := Count.sum_nn (n:=n) (fun i _ => q i)
  by_cases e : Moments.partialSum b n=0
  · rw [e];grind
  rw [show x*Moments.partialSum b n=Moments.partialSum b n*x by grind]
  apply High.mulSup u.2 (show 0 < Moments.partialSum b n by grind)
  intro m
  rw [show Moments.partialSum b n*Moments.partialSum a m=Moments.partialSum a m*Moments.partialSum b n by grind]
  exact le_trans (boundsC p q m n).1 (t _)

theorem scaleInf (p : High.Sum a x) (l : 0<y) :
    High.Sum (fun i => y*a i) (y*x) := by
  refine ⟨fun n => ?_, fun z h => High.mulSup p.2 l (fun n => ?_)⟩
  · rw [Count.sum_scale];exact mul_le_mul_of_nonneg_left (p.1 n) (le_of_lt l)
  rw [←Count.sum_scale]
  exact h n

theorem buildProduct (hc : CompleteUnit R) (p : Entire a) (q : Entire b) (l : 0<y)
    {X Y : R → R} (f : Represents a X) (g : Represents b Y) :
    ∃ W, Entire (fun i => y*con a b i) ∧ Realizes (fun i => y*con a b i) W ∧
      ∀ r, 0 ≤ r → (W r).v=y*(X r*Y r) := by
  have v : Represents (fun i => y*con a b i) (fun r => y*(X r*Y r)) := by
    intro r hr
    have eq : term (fun i => y*con a b i) r=fun i => y*term (con a b) r i := by
      funext i; unfold term;grind
    rw [eq,distribute]
    exact scaleInf (productInf (p.pos hr) (q.pos hr) (f r hr) (g r hr)) l
  have z : Entire (fun i => y*con a b i) :=
    ⟨fun i => mul_nonneg (le_of_lt l) (cn p.nn q.nn i),fun r hr => ⟨_,(v r hr).1⟩⟩
  obtain ⟨W,w⟩ := z.realize hc
  refine ⟨W,z,w,fun r hr => ?_⟩
  exact le_antisymm ((w.val r hr).2 _ (v r hr).1) ((v r hr).2 _ (w.val r hr).1)
#print axioms buildProduct
end Correct
