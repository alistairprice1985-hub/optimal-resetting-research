import Coefficient
import FiniteChain
import CriticalDerivative
import TransientEmbedded

open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree FirstStep
open Lean.Grind.Field.IsOrdered Transient Permutations
namespace FiniteChain
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {H : Mat R} {xs : List Nat} {p : Nat → R → R} {t r : R}

theorem fromGraph (nd : xs.Nodup)
    (off : Off xs (fun i j => H i j t)) (row : Row xs (fun i j => H i j t))
    (esc : Escapes xs (fun i j => H i j t)) (pn : ∀ i ∈ xs, 0 ≤ p i t) :
    Physical H xs p t := ⟨(graphIff nd off row).mpr esc,row,pn⟩

theorem eventLimit (hc : CompleteUnit R) (nd : xs.Nodup)
    (norm : normalized p xs) (ok : Physical H xs p t) (hr : 0 ≤ r) :
    let h := fun i j => H i j t
    let u := fun i => p i t
    Stopped xs (kernel h u r) ∧
      Converges (fun n => avg xs u (truncated xs (kernel h u r) (holding h r) n))
        (mean H xs p t r) := by
  obtain ⟨st,x,_,_,sol,lim⟩ := embedded hc nd H p t r ok.escape.1 ok.row
    (necessity ok.escape) norm ok.mass hr
  refine ⟨st,?_⟩
  have e := (sol _).mp (ok.sol nd norm hr)
  rw [e]
  exact lim

theorem averageForm (n : Nat) (u : Nat → R)
    (totalMass : avg xs u (fun _ => 1) = 1) (pn : ∀ i ∈ xs, 0 ≤ u i)
    (f : Nat → R → R) (hf : ∀ i ∈ xs, Critical.Form true n (f i)) :
    Critical.Form true n (fun x => avg xs u (fun i => f i x)) := by
  classical
  induction n generalizing f with
  | zero =>
    have zero : (fun x => avg xs u (fun i => f i x)) = (fun _ => 0) := by
      funext x
      apply vanish
      intro i hi
      simp only [(hf i hi).zeroDegree]
      grind
    rw [zero]
    exact .zero
  | succ n ih =>
    have exist (i : Nat) : ∃ a : R, ∃ g : R → R, i ∈ xs →
        0 < a ∧ Critical.Form true n g ∧ ∀ x, f i x = a + x*g x := by
      by_cases h : i ∈ xs
      · have b := hf i h
        generalize f i = f' at *
        cases b with
        | @step _ v a pos tail => exact ⟨a,v,fun _ => ⟨pos rfl,tail,fun _ => rfl⟩⟩
      · exact ⟨0,fun _ => 0,fun hi => False.elim (h hi)⟩
    let a := fun i => Classical.choose (exist i)
    have gex (i : Nat) : ∃ g : R → R, i ∈ xs →
        0 < a i ∧ Critical.Form true n g ∧ ∀ x, f i x = a i + x*g x :=
      Classical.choose_spec (exist i)
    let g := fun i => Classical.choose (gex i)
    have data (i : Nat) (hi : i ∈ xs) :
        0 < a i ∧ Critical.Form true n (g i) ∧ ∀ x, f i x = a i + x*g i x :=
      Classical.choose_spec (gex i) hi
    have pos := avgPos u a totalMass pn (fun i h => (data i h).1)
    have prev := ih g (fun i h => (data i h).2.1)
    have eq : (fun x => avg xs u (fun i => f i x)) =
        fun x => avg xs u a + x * avg xs u (fun i => g i x) := by
      funext x
      unfold avg
      rw [←scale,←plus]
      apply congrTotal
      intro i h
      simp only [(data i h).2.2]; grind
    rw [eq]
    exact .step (fun _ => pos) prev

theorem Physical.denominator (ok : Physical H xs p t) (nd : xs.Nodup)
    (norm : normalized p xs) :
    Critical.Form true xs.length (B H xs (terms R xs) p t) := by
  have norm' := norm t
  rw [blendTotal] at norm'
  have h := averageForm xs.length (fun i => p i t) (xs:=xs) norm' ok.mass
    (fun i r => column H xs (terms R xs) i t r)
    (fun i hi => Coeff.columnForm H nd i hi t ok.escape)
  have eq : B H xs (terms R xs) p t = fun r => avg xs (fun i => p i t)
      (fun i => column H xs (terms R xs) i t r) := by
    funext r; unfold B; rw [blendTotal]; rfl
  rw [eq]
  exact h

theorem Physical.inverse (ok : Physical H xs p t) (nd : xs.Nodup)
    (norm : normalized p xs) (hr : 0 ≤ r) :
    A H xs (terms R xs) p t r / B H xs (terms R xs) p t r = (mean H xs p t r)⁻¹ := by
  have eq := cleared H xs nd _ (signed R xs nd) (validTerms R xs nd) p t r _
    (ok.sol nd norm hr)
  have d := ok.nonsingular nd hr
  have nz : B H xs (terms R xs) p t r ≠ 0 := by
    intro h
    have p0 := (ok.uniqueMean nd norm hr).1
    have aa := Minimal.cancel (show mean H xs p t r ≠ 0 by grind)
      (b:=A H xs (terms R xs) p t r) (eq.trans h)
    unfold A at aa
    grind
  have e := Field.mul_inv_cancel nz
  have m := Field.inv_mul_cancel (show mean H xs p t r ≠ 0 by
    have := (ok.uniqueMean nd norm hr).1; grind)
  rw [Field.div_eq_mul_inv]
  have aux := congrArg (fun z => (mean H xs p t r)⁻¹ * z *
      (B H xs (terms R xs) p t r)⁻¹) eq
  grind

theorem lengthPositive (norm : normalized p xs) : 0 < xs.length := by
  cases xs with
  | nil =>
    have := norm 0
    simp only [blend] at this
    have := zero_lt_one (R:=R)
    grind
  | cons => simp

/-- Local minima may have distinct heights and need not be strict.
The physical hypotheses imply positivity of all denominator coefficients. -/
theorem localMinima (hc : CompleteUnit R) (H : Mat R) (hH : ∀ i j, Good (H i j))
    (xs : List Nat) (nd : xs.Nodup)
    (p : Nat → R → R) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (t : R) (ok : Physical H xs p t)
    (nc : ∃ x, 0 < x ∧ mean H xs p t x ≠ mean H xs p t 0)
    (rates : List R) (ord : rates.Pairwise (· < ·))
    (mins : ∀ x ∈ rates, 0 < x ∧ Critical.LocalMin (mean H xs p t) x)
    (z : Nat) (endpoint : z = 0 ∨ (z = 1 ∧ Critical.LocalMin (mean H xs p t) 0)) :
    2*rates.length+z+1 ≤ xs.length := by
  have pos := lengthPositive norm
  have f := Minimal.freeze (degree H hH xs nd _ (validTerms R xs nd) p hp norm).2 t
  have u := ok.denominator nd norm
  have e : xs.length = (xs.length-1)+1 := by omega
  rw [e] at f u
  have h := Critical.localMinima hc f u (mean H xs p t)
    (fun _ hr => (ok.uniqueMean nd norm hr).1) (fun _ hr => ok.inverse nd norm hr)
    nc rates ord mins z endpoint
  omega

#print axioms eventLimit
#print axioms localMinima
end FiniteChain
