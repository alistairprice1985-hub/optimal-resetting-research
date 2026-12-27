import MixJet
import ShortUnique
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Green
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {V : Type} {r s t h u v w m L K : R}

/-- Positive symmetric form expressed without any analytic assumptions.
The quadratic test is positivity on all two-vector combinations. -/
structure Form (P : V → V → R) : Prop where
  sym : ∀ x y, P x y = P y x
  nonneg : ∀ x, 0 ≤ P x x
  quad : ∀ x y a b, 0 ≤ a^2*P x x + 2*a*b*P x y + b^2*P y y

variable {P Q : V → V → R}

theorem sqPos (e : v ≠ 0) : 0 < v^2 := by
  by_cases h : 0 < v
  · have := mul_pos h h; grind
  have p : v < 0 := by grind
  have := mul_pos_of_neg_of_neg p p; grind

theorem Form.cs (p : Form P) (x y : V) : (P x y)^2 ≤ P x x*P y y := by
  have l := p.nonneg x
  by_cases e : 0 < P x x
  · have := p.quad x y (-(P x y)) (P x x)
    apply YLow.cancel e
    grind
  have z : P x x=0 := by grind
  by_cases t : P x y=0
  · rw [z,t]; grind
  have j := p.quad x y (-(1+P y y)) (P x y)
  rw [z] at j
  have := mul_nonneg (le_of_lt (sqPos t)) (p.nonneg y)
  have := sqPos t
  grind

theorem Form.abs (p : Form P) (x y : V) :
    -(P x x+P y y) ≤ P x y ∧ P x y ≤ P x x+P y y := by
  have := p.nonneg x
  have := p.nonneg y
  have := p.quad x y 1 1
  have := p.quad x y 1 (-1)
  grind

theorem Form.shift (p : Form P) (q : Form Q) (hr : 0 ≤ r) :
    Form (fun x y => P x y+r*Q x y) := by
  refine ⟨?_,fun x => ?_,?_⟩
  · intro x y
    rw [p.sym x y,q.sym x y]
  · have := p.nonneg x
    have := mul_nonneg hr (q.nonneg x)
    grind
  · intro x y a b
    have := p.quad x y a b
    have := mul_nonneg hr (q.quad x y a b)
    grind

/-- Physical weak resolvent equations for A = weighted L² mass
and B = unweighted L² pairing of weighted tails.
f r solves (I+rG)f=1, g r and j r solve the same linear problem with
right-hand sides G(f r) and G(g r). -/
structure Arm (V R : Type) [Field R] [LE R] [LT R] where
  A : V → V → R
  B : V → V → R
  a : Form A
  b : Form B
  C : R
  c : 0 ≤ C
  op : ∀ x, B x x ≤ C*A x x
  f : R → V
  g : R → V
  j : R → V
  base : ∀ r, 0 ≤ r → ∀ x, A (f r) x+r*B (f r) x=A (f 0) x
  next : ∀ r, 0 ≤ r → ∀ x, A (g r) x+r*B (g r) x=B (f r) x
  again : ∀ r, 0 ≤ r → ∀ x, A (j r) x+r*B (j r) x=B (g r) x

namespace Arm
variable (p : Arm V R)

def mass := p.A (p.f 0) (p.f 0)
def rho (r : R) := p.A (p.f 0) (p.f r)
def loss (r : R) := p.B (p.f r) (p.f r)
def energy (r : R) := p.B (p.f r) (p.g r)
def X (r : R) : Jet R := ⟨p.rho r,-p.loss r,2*p.energy r⟩

theorem tail (hr : 0 ≤ r) : Tail (p.X r) := by
  have a := p.base r hr (p.f r)
  have g := p.next r hr (p.g r)
  have c := p.next r hr (p.f r)
  have q := p.a.shift p.b hr
  have f0 := q.nonneg (p.f r)
  have f1 := q.nonneg (p.g r)
  have h := q.cs (p.g r) (p.f r)
  have d := p.b.nonneg (p.f r)
  rw [a,g,c] at h
  constructor <;> simp only [X,rho,loss,energy] <;> grind

#print axioms tail
end Arm
end Short.Green
