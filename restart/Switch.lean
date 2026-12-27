import SwitchNewton
import SwitchConservative
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

open FiniteChain

/-- The one external matrix inequality. Derivatives of the characteristic
polynomial at zero are log-concave for the negative of a conservative
generator. This form is weaker than the binomially normalized Newton bound. -/
def ConservativeNewton (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] : Prop :=
  ∀ (xs : List Nat) (D : Matrix R), xs.Nodup → Off xs D →
    (∀ i ∈ xs, act xs D (fun _ => 1) i=0) →
    ∀ z : P R, (∀ x, z.val x=det (fixed D) xs (terms R xs) 0 x) → z.LC xs.length

theorem physicalModel (newton : ConservativeNewton R)
    (hH : ∀ i j, Good (H i j)) (nd : xs.Nodup)
    (hp : ∀ i, Good (p i)) (norm : normalized p xs) (ok : Physical H xs p t)
    (len : xs.length=d+1) : ∃ f g z, Model (withDelay H xs p t) d f g z := by
  have a := Minimal.freeze (degree H hH xs nd _ (validTerms R xs nd) p hp norm).2 t
  have b := ok.denominator nd norm
  rw [len] at a b
  let f : P R := ⟨_,(Form.general a).expr⟩
  let g : P R := ⟨_,b.expr⟩
  let z : P R := ⟨_,Expr.id.mul b.expr⟩
  obtain ⟨off,row⟩ := conservative norm ok
  have v := newton xs (restore H xs p t) nd off row z (fun x => (determinant nd H norm t x).symm)
  rw [len] at v
  have w (x : R) : withDelay H xs p t 0 x=mean H xs p t x := by
    rw [withDelay_eq]; grind
  refine ⟨f,g,z,⟨?_,?_⟩,a,b,fun _ => rfl,fromNewton (fun _ => rfl) b v,
    fun _ l => ok.positiveA nd norm l,?_⟩
  · intro x hx; rw [w]; exact (ok.uniqueMean nd norm hx).1
  · intro c x _ _; rw [w,withDelay_eq]; grind
  · intro x hx; rw [w]
    exact cleared H xs nd _ (signed R xs nd) (validTerms R xs nd) p t x _ (ok.sol nd norm hx)

/-- Across any finite selection of positive costs in decreasing order,
with any strictly increasing list of distinct global optimizers per cost,
the total number of additional contacts is bounded by floor((N−1)/2). -/
theorem switches (hc : CompleteUnit R) (newton : ConservativeNewton R)
    (hH : ∀ i j, Good (H i j)) (nd : xs.Nodup)
    (hp : ∀ i, Good (p i)) (norm : normalized p xs) (ok : Physical H xs p t)
    (bs : List (Block R)) (ord : bs.Pairwise (fun s u => u.cost<s.cost))
    (mins : ∀ b ∈ bs, Qualified (withDelay H xs p t) b) :
    weight bs ≤ (xs.length-1)/2 := by
  have := lengthPositive norm
  obtain ⟨_,_,_,m⟩ := physicalModel newton hH nd hp norm ok
    (show xs.length=xs.length-1+1 by omega)
  have := m.bound hc bs ord mins
  omega

#print axioms switches
end Switch
