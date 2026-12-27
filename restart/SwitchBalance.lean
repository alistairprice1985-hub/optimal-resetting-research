import SwitchLive
import SwitchDelay
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}


theorem regroup {f : Site R → R}
    (p : ∀ j∈xs, f j=(a-1)*travel j r+a*(θ X j*bump j r-θ X j*j.mass)) :
    total xs f=(a-1)*total xs (fun j => travel j r)+a*(wave xs X r-massX xs X) := by
  induction xs with
  | nil => simp only [total,wave,massX]; grind
  | cons j xs ih =>
    have e := ih (fun i l => p i (by simp [l]))
    have b := p j (by simp)
    unfold wave massX at *
    simp only [total]; grind

namespace Safe
variable (g : Safe z xs u τ H X)
include g

theorem balance (l : 0≤r) :
    (8*u*active z xs u τ H X r)*(time xs τ H r+lost τ H r+wave xs X r)=
    time xs τ H r := by
  obtain ⟨x,w,sol⟩ := g.system l
  rw [←w]
  have br (j : Site R) (hj : j∈xs) :
      out j*(x 0-x (left j))=(8*u*x 0-1)*travel j r+
        8*u*x 0*(θ X j*bump j r-θ X j*j.mass) := by
    have f := sol (left j) (stateMem.mpr (.inr (.inr ⟨j,hj,.inl rfl⟩)))
    have b := sol (right j) (stateMem.mpr (.inr (.inr ⟨j,hj,.inr rfl⟩)))
    rw [((model z xs u τ H X).pair g.nd hj).1] at f
    rw [((model z xs u τ H X).pair g.nd hj).2] at b
    exact oneBranch (g.v _ hj) l (y:=x (right j)) f b
  have base : 2*H*τ*(x 0-x 1)=(8*u*x 0-1)*pad τ H r+8*u*x 0*(lost τ H r-H) := by
    by_cases t : z=true
    · have q := sol 1 (stateMem.mpr (.inr (.inl ⟨t,rfl⟩)))
      rw [Rows.base] at q
      exact oneBase g.tp l q
    rw [g.absent (by cases z <;> simp_all)]
    unfold pad lost; simp only [Field.div_eq_mul_inv]; grind
  have s := sol 0 (by simp [states])
  rw [Rows.central] at s
  dsimp only [model] at s
  rw [regroup (f:=fun j => out j*(x 0-x (left j))) br,base] at s
  unfold time
  grind

end Safe
#print axioms Safe.balance
end Switch.Design
