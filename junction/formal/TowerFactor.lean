import TowerJet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {F G : Nat → R → R} {k : Nat}
def fac : Nat → R
  | 0 => 1
  | i+1 => ((i+1:Nat):R)*fac i
def signFac : Nat → R
  | 0 => 1
  | i+1 => -((i+1:Nat):R)*signFac i
def ordinary (F : Nat → R → R) (i : Nat) (x : R) := signFac i*F i x
theorem pos (i : Nat) : 0<(fac i:R) := by
  induction i with
  | zero => exact zero_lt_one
  | succ i h => exact mul_pos (cast_pos i) h
theorem signs (i : Nat) : (signFac i:R)=fac i ∨ (signFac i:R) = -fac i := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i h =>
    rw [signFac,fac]
    rcases h with h|h
    · right; rw [h];grind
    left; rw [h];grind
theorem valid (f : Ladder F k) : Valid (ordinary F) k := by
  intro i hi
  apply ((Der.const (signFac i)).mul (f i hi)).eq
  intro x
  rw [ordinary,signFac]
  grind
theorem unique (f : Valid F k) (g : Valid G k)
    (eq : ∀ x,0<x → F 0 x=G 0 x) (i : Nat) (h : i≤k) : ∀ x,0<x → F i x=G i x := by
  induction i with
  | zero => exact eq
  | succ i ih => exact fun _ p => (f i (by omega)).unique (g i (by omega)) (ih (by omega)) p

theorem power (n : Nat) : Der (fun x:R => x^(n+1)) (fun x => ((n+1:Nat):R)*x^n) := by
  induction n with
  | zero =>
    have e : (fun x:R => x^(0+1))=fun x => x := by funext x;grind
    rw [e]
    apply Der.id.eq
    intro x
    rw [Semiring.natCast_succ,Semiring.natCast_zero];grind
  | succ n ih =>
    have e : (fun x:R => x^(n+1+1))=fun x => x^(n+1)*x := by funext x;rw [Semiring.pow_succ]
    rw [e]
    apply (ih.mul Der.id).eq
    intro x
    rw [Semiring.natCast_succ (n+1),Semiring.pow_succ x n]
    grind
#print axioms power
end Tower
