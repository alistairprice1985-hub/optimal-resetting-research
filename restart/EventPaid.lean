import DelayExtrema

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain
namespace EventPaid
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A fresh independent draw from a finite law of nonnegative charges.
The first entry of each pair is its probability. -/
structure Charge (R : Type) [Field R] [LE R] where
  draws : List (R × R)
  mass : total draws (fun u => u.1) = 1
  valid : ∀ u ∈ draws, 0 ≤ u.1 ∧ 0 ≤ u.2

def Charge.cost (D : Charge R) := total D.draws (fun u => u.1*u.2)

def constant (c : R) (hc : 0 ≤ c) : Charge R :=
  ⟨[(1,c)],by simp [total]; grind,by simp; grind⟩

theorem constantCost (c : R) (hc : 0 ≤ c) : (constant c hc).cost = c := by
  simp [Charge.cost,constant,total]; grind

theorem Charge.nonnegative (D : Charge R) : 0 ≤ D.cost := by
  have aux (xs : List (R × R)) (h : ∀ u ∈ xs, 0 ≤ u.1 ∧ 0 ≤ u.2) :
      0 ≤ total xs (fun u => u.1*u.2) := by
    induction xs with
    | nil => rw [total]; grind
    | cons u us ih =>
      have p := h u (by simp)
      have := mul_nonneg p.1 p.2
      have := ih (fun v hv => h _ (by simp [hv]))
      rw [total]; grind
  exact aux _ D.valid

def fresh (D : Charge R) (x : R) := total D.draws (fun u => u.1*(u.2+x))

theorem freshEq (D : Charge R) (x : R) : fresh D x = D.cost + x := by
  have e : fresh D x = total D.draws (fun u => u.1*u.2 + x*u.1) := by
    apply congrTotal; intros; grind
  rw [e,plus,scale,D.mass,Semiring.mul_one]
  rfl

/-- The ordinary branch never includes a reset charge. On the reset
branch the charge is included even when this is the last budgeted
event, or the reset returns to the same state. Absorption contributes
no continuation. The coefficient b prices active holding time. -/
def reward (xs : List Nat) (A : Matrix R) (p : Nat → R) (r b : R)
    (D : Charge R) : Nat → Nat → R
  | 0 => fun _ => 0
  | n+1 => fun i =>
    let x := reward xs A p r b D n
    b * holding A r i + total xs (fun j =>
      holding A r i*(if i=j then 0 else -A i j)*x j +
      holding A r i*r*p j*fresh D (x j))

variable {xs : List Nat} {A : Matrix R} {p : Nat → R} {r : R}

theorem step (work : Works xs A) (norm : avg xs p (fun _ => 1) = 1)
    (hr : 0 ≤ r) (b : R) (D : Charge R) (n i : Nat) (hi : i ∈ xs) :
    reward xs A p r b D (n+1) i =
      (b+r*D.cost)*holding A r i +
        act xs (kernel A p r) (reward xs A p r b D n) i := by
  let x := reward xs A p r b D n
  let g := fun j => x j * kernel A p r i j
  let v := holding A r i*r*D.cost
  have e : reward xs A p r b D (n+1) i =
      b*holding A r i + total xs (fun j => g j + v*(p j*1)) := by
    rw [reward]
    apply congrArg (fun y => b*holding A r i + y)
    apply congrTotal
    intro j _
    unfold g v x
    rw [freshEq,probabilities work hr p i hi]
    grind
  unfold avg at norm
  rw [e,plus,scale,norm]
  unfold g v x act
  grind

/-- The time multiplier and the expected number of resets follow
from the two branches, already for each finite event budget. -/
theorem factor (work : Works xs A) (norm : avg xs p (fun _ => 1) = 1)
    (hr : 0 ≤ r) (b : R) (D : Charge R) (n : Nat) :
    ∀ i ∈ xs, reward xs A p r b D n i =
      (b+r*D.cost)*truncated xs (kernel A p r) (holding A r) n i := by
  induction n with
  | zero => intro i _; rw [reward,truncated]; grind
  | succ n ih =>
    intro i hi
    rw [step work norm hr b D n i hi,truncated,Semiring.left_distrib]
    unfold act
    rw [←scale]
    apply congrArg (fun y => (b+r*D.cost)*holding A r i + y)
    apply congrTotal
    intro j hj
    rw [ih j hj]
    grind

def expected (xs : List Nat) (A : Matrix R) (p : Nat → R)
    (r b : R) (D : Charge R) (n : Nat) := avg xs p (reward xs A p r b D n)

def active (xs : List Nat) (A : Matrix R) (p : Nat → R) (r : R) (n : Nat) :=
  avg xs p (truncated xs (kernel A p r) (holding A r) n)

theorem expectedEq (work : Works xs A) (norm : avg xs p (fun _ => 1) = 1)
    (hr : 0 ≤ r) (b : R) (D : Charge R) (n : Nat) :
    expected xs A p r b D n = (b+r*D.cost)*active xs A p r n := by
  unfold expected active avg
  rw [←scale]
  apply congrTotal
  intro i hi
  rw [factor work norm hr b D n i hi]
  grind

theorem resets (work : Works xs A) (norm : avg xs p (fun _ => 1) = 1)
    (hr : 0 ≤ r) (n : Nat) :
    expected xs A p r 0 (constant 1 zero_le_one) n = r*active xs A p r n := by
  rw [expectedEq work norm hr,constantCost]
  grind

#print axioms factor
#print axioms resets
end EventPaid
