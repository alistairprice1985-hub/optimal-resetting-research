import WitnessOperator
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable {m g : Table R} {a' : SeqR R}

def bump (s c : R) (g : Table R) : Table R
  | 0 => fun x => c+(s-x)*g 0 x
  | i+1 => fun x => g i x+(s-x)*g (i+1) x

def poly (s : R) : Nat → SeqR R → Table R
  | 0,a => fun j _ => if j=0 then a 0 else 0
  | n+1,a => bump s (a 0) (poly s n (fun i => a (i+1)))

open Moments in
theorem bumpLadder (d : Moments.Ladder g N) : Moments.Ladder (bump s c g) N := by
  intro i hi
  have e := (Der.const s).sub Der.id
  cases i with
  | zero =>
    apply ((Der.const c).add (e.mul (d 0 hi))).eq
    intro x
    rw [bump,Semiring.natCast_one]
    grind
  | succ i =>
    apply ((d i (by omega)).add (e.mul (d (i+1) hi))).eq
    intro x
    rw [bump,Semiring.natCast_succ (i+1)]
    grind

theorem polyLadder (s : R) (n : Nat) (a : SeqR R) (N : Nat) :
    Moments.Ladder (poly s n a) N := by
  induction n generalizing a with
  | zero =>
    intro i hi
    apply (Moments.Der.const (if i=0 then a 0 else 0)).eq
    intro x
    simp only [poly,Nat.succ_ne_zero,if_false]
    grind
  | succ n ih => exact bumpLadder (ih _)

theorem polyAt (l : i≤n) : poly s n a' i s=a' i := by
  induction n generalizing a' i with
  | zero => obtain rfl : i=0 := (by omega); simp [poly]
  | succ n ih =>
    cases i with
    | zero => rw [poly,bump]; grind
    | succ i =>
      rw [poly,bump]
      dsimp only
      rw [ih (i:=i) (by omega)]
      grind

theorem polyApprox (hc : CompleteUnit R) (hs : 0<s)
    (d : Moments.Ladder m (N+1)) (l : n≤N) :
    OrderBound (fun x => m 0 x-poly s n (fun i => m i s) 0 x) s (n+1) := by
  apply finiteOrder (j:=0) (k:=n) hc hs
    (diffLadder d (polyLadder s n (fun i => m i s) (N+1))) (by omega)
  intro i hi
  rw [Nat.zero_add,polyAt hi]
  grind

#print axioms polyApprox

end Witness
