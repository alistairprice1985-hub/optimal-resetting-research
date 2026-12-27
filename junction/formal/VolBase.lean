import TaylorPath
import TaylorOffset
import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Inside (L x : R) := 0 ≤ x ∧ x ≤ L
def mono (n : Nat) (x : R) := x^n
def lin (f : R → R) (t : R) (g : R → R) := fun x => f x+t*g x
def scale (t : R) (f : R → R) := fun x => t*f x
def Nonneg (L : R) (f : R → R) := ∀ x, Inside L x → 0 ≤ f x
def Below (L : R) (f g : R → R) := ∀ x, Inside L x → f x ≤ g x

/-- A positive linear operator on a test class, localized to [0,L].
The class permits restriction to integrable functions in applications. -/
structure Op (L : R) where
  T : (R → R) → R → R
  good : (R → R) → Prop
  poly : ∀ n, good (mono n)
  maps : ∀ {f}, good f → good (T f)
  nn : ∀ {f}, good f → Nonneg L f → Nonneg L (T f)
  compare : ∀ {f g t}, good f → good g → Below L f (scale t g) →
    Below L (T f) (scale t (T g))
  linear : ∀ {f g h t}, good f → good g → good h →
    (∀ x, Inside L x → f x=g x+t*h x) →
    ∀ x, Inside L x → T f x=T g x+t*T h x

variable {L x r m t : R} {f g h : R → R} {op : Op L}

def iter (op : Op L) (f : R → R) : Nat → R → R
  | 0 => f
  | n+1 => op.T (iter op f n)

theorem admissible (p : op.good f) (n : Nat) : op.good (iter op f n) := by
  induction n with
  | zero => exact p
  | succ n ih => exact op.maps ih

theorem nn (p : op.good f) (l : Nonneg L f) (n : Nat) : Nonneg L (iter op f n) := by
  induction n with
  | zero => exact l
  | succ n ih => exact op.nn (admissible p n) ih

theorem estimate (p : op.good f) (q : op.good g) (a : Below L f (scale t g)) (n : Nat) :
    Below L (iter op f n) (scale t (iter op g n)) := by
  induction n with
  | zero => exact a
  | succ n ih => exact op.compare (admissible p n) (admissible q n) ih

/-- Physical solution U(r,x) = f(x) + r (T U(r,.))(x) for r ≥ 0.
Only nonnegativity, boundedness and the equation in space are assumed. -/
structure Solves (op : Op L) (f : R → R) (U : R → R → R) : Prop where
  init : op.good f
  positive : Nonneg L f
  test : ∀ r, 0 ≤ r → op.good (U r)
  sign : ∀ r, 0 ≤ r → Nonneg L (U r)
  ub : ∀ r, 0 ≤ r → ∃ m, 0 ≤ m ∧ ∀ x, Inside L x → U r x ≤ m
  equation : ∀ r, 0 ≤ r → ∀ x, Inside L x → U r x=f x+r*op.T (U r) x

variable {U V : R → R → R}

theorem Solves.step (s : Solves op f U) (hr : 0 ≤ r) (n : Nat) :
    ∀ x, Inside L x →
      iter op (U r) n x=iter op f n x+r*iter op (U r) (n+1) x := by
  induction n with
  | zero => exact s.equation r hr
  | succ n ih =>
    exact op.linear (admissible (s.test r hr) n) (admissible s.init n)
      (admissible (s.test r hr) (n+1)) ih

def coeff (op : Op L) (f : R → R) (x : R) (n : Nat) := iter op f n x

theorem Solves.exact (s : Solves op f U) (hr : 0 ≤ r) (hx : Inside L x) (n : Nat) :
    U r x=Moments.partialSum (term (coeff op f x) r) n+r^n*iter op (U r) n x := by
  induction n with
  | zero => rw [Moments.partialSum,Semiring.pow_zero,iter]; grind
  | succ n ih =>
    have step := s.step hr n x hx
    have t := congrArg (fun z => r^n*z) step
    dsimp only at t
    rw [Moments.partialSum,Semiring.pow_succ]
    unfold term coeff at *
    grind

theorem Solves.upper (s : Solves op f U) (hr : 0 ≤ r) (hx : Inside L x) (n : Nat) :
    Moments.partialSum (term (coeff op f x) r) n ≤ U r x := by
  have h := mul_nonneg (High.pow_nn hr n) (nn (s.test r hr) (s.sign r hr) n x hx)
  have := s.exact hr hx n
  grind

theorem Solves.entire (s : Solves op f U) (hx : Inside L x) : Entire (coeff op f x) :=
  ⟨fun i => nn s.init s.positive i x hx,fun r hr => ⟨U r x,s.upper hr hx⟩⟩

#print axioms Solves.entire
end Short.Vol
