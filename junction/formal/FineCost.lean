import FineProduct
import FixEdge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

open Brouwer (Box Scalar)

def total : Nat → (Nat → R) → R
  | 0,_ => 0
  | k+1,l => total k l+l k

theorem totalBound (h : ∀ i,i<k → norm (l i)≤b) : norm (total k l)≤(k:R)*b := by
  induction k with
  | zero => rw [total,normPos (le_refl _),Semiring.natCast_zero];grind
  | succ k ih =>
    rw [total,Semiring.natCast_succ]
    apply le_trans (triangle _ _)
    have :=ih (fun i u => h i (by omega)); have :=h k (by omega);grind

theorem weighted (v : Box k θ) (h : ∀ i,i<k → norm (l i)≤b) :
    norm (total k (fun i => θ i*l i))≤(k:R)*b := by
  apply totalBound
  intro i a
  obtain ⟨j,u⟩:=v.2 i a
  rw [normMul,normPos j]
  have :=mulWeak j (normNN _) u (h i a);grind

variable {F : Nat → Nat → R}
def combine (k : Nat) (F : Nat → Nat → R) (θ : Nat → R) : Nat → R :=
  fun j => total k (fun i => θ i*F i j)

theorem sumRead (n k : Nat) (F : Nat → Nat → R) (θ : Nat → R) (y : R) :
    read (combine k F θ) n y=total k (fun i => θ i*read (F i) n y) := by
  induction k with
  | zero => exact (zeros n).2 y
  | succ k ih =>
    change read (fun j => combine k F θ j+θ k*F k j) n y=_
    rw [readAdd,readScale,ih,total]

theorem sumCont (l : j≤k) (F : Nat → Nat → R) (i : Nat) :
    Scalar k (Box k) (fun θ => combine j F θ i) := by
  induction j with
  | zero => exact Scalar.const _
  | succ j ih =>
    exact (ih (by omega)).add ((Scalar.coord j (by omega)).mul (Scalar.const _))

theorem sumStop (h : ∀ i,i<k → stop n (F i)) : stop n (combine k F θ) := by
  intro j u
  induction k with
  | zero => rfl
  | succ k ih =>
    change combine k F θ j+θ k*F k j=0
    rw [ih (fun i r => h i (by omega)),h k (by omega) j u]
    grind

theorem errorId (θ l p : Nat → R) (k : Nat) :
    total k (fun i => θ i*l i)-total k (fun i => θ i*p i)=
      total k (fun i => θ i*(l i-p i)) := by
  induction k with
  | zero => simp only [total];grind
  | succ k ih => simp only [total];grind
#print axioms errorId
end Fine

end Optical.Taper
