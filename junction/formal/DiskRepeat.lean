import DiskTrace
import CountShift
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {u f : Nat → R} {m : Nat → R → R}

theorem mult_le (u : Nat → R) (x y : R) (n : Nat) : mult u x y n ≤ n := by
  classical
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [mult]; split <;> omega

theorem mult_span (l : k < mult f x 0 n) :
    ∃ i j, i+k ≤ j ∧ j < n ∧ f i = x ∧ f j = x := by
  classical
  induction n generalizing k with
  | zero => rw [mult] at l; omega
  | succ n ih =>
    by_cases p : k < mult f x 0 n
    · obtain ⟨i,j,t,v,a,b⟩ := ih p
      exact ⟨i,j,t,by omega,a,b⟩
    rw [mult] at l
    split at l
    · rename_i v
      cases k with
      | zero => exact ⟨n,n,by omega,by omega,v.1,v.1⟩
      | succ k =>
        obtain ⟨i,j,t,w,a,_⟩ := ih (k:=k) (by omega)
        exact ⟨i,n,by omega,by omega,a,v.1⟩
    omega

theorem repeatOrder (hc : CompleteUnit R) (hk : 0 < K)
    (d : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b u)
    (s : Count.Scaled u f n K) (l : k < mult f x 0 n) :
    ∃ i, i < n ∧ f i = x ∧ OrderBound (m 1) (u i) (k+1) := by
  obtain ⟨i,j,h,w,e,q⟩ := mult_span l
  have l1 := s i (by omega)
  have l2 := s j w
  have r : u i = u j := by
    by_cases g : u i < u j
    · have := mul_lt_mul_of_pos_left g hk; rw [←l1,←l2,e,q] at this; grind
    have := roots.mono i j (by omega) w
    grind
  refine ⟨i,by omega,e,finiteOrder hc (roots.range i (by omega)).1 d (by omega) ?_⟩
  intro t ht
  have p := roots.mono i (i+t) (by omega) (by omega)
  have v := roots.mono (i+t) j (by omega) w
  have a := roots.vanish i (i+t) (by omega) (by omega) (by grind)
  rw [show i+t-i=t by omega] at a
  unfold Moments.Stationary at a
  rw [Nat.add_comm 1]
  exact a

#print axioms repeatOrder

end DiskProof
