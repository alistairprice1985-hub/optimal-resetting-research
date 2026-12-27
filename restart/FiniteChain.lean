import Elimination
import TransientRestart
import Global
import DelayMonic
import Minimal

open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree FirstStep
open Lean.Grind.Field.IsOrdered Transient Permutations
namespace FiniteChain
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- H is the negative transient generator. A positive potential
certifies escape. Conditions concern the specified parameter t. -/
structure Physical (H : Mat R) (xs : List Nat) (p : Nat → R → R) (t : R) : Prop where
  escape : Works xs (fun i j => H i j t)
  row : Row xs (fun i j => H i j t)
  mass : ∀ i ∈ xs, 0 ≤ p i t

def mean (H : Mat R) (xs : List Nat) (p : Nat → R → R) : Fn R :=
  fun t r => B H xs (terms R xs) p t r / A H xs (terms R xs) p t r

variable {H : Mat R} {xs : List Nat} {p : Nat → R → R} {t r : R}

theorem Physical.nonsingular (ok : Physical H xs p t) (nd : xs.Nodup)
    (hr : 0 ≤ r) : det H xs (terms R xs) t r ≠ 0 := by
  rw [valueAt]
  have h : 0 < value xs (fun i j => L H i j t r) :=
    valuePos nd (worksShift nd ok.escape hr)
  grind

/-- The explicit finite quotient equals the uniquely determined
first-step mean. This holds for every nonnegative reset rate. -/
theorem Physical.uniqueMean (ok : Physical H xs p t) (nd : xs.Nodup)
    (norm : normalized p xs) (hr : 0 ≤ r) :
    0 < mean H xs p t r ∧ (∀ m, Solves H xs p t r m ↔ m = mean H xs p t r) := by
  obtain ⟨M,pos,sol⟩ := resolved nd H p t r ok.escape ok.row norm ok.mass hr
  have eq := cleared H xs nd _ (signed R xs nd) (validTerms R xs nd) p t r M ((sol M).mpr rfl)
  have d := ok.nonsingular nd hr
  have nonzero : A H xs (terms R xs) p t r ≠ 0 := by
    intro bad
    rw [bad] at eq
    unfold A at bad
    grind
  have val : mean H xs p t r = M := by
    unfold mean
    rw [Field.div_eq_mul_inv,←eq]
    have := Field.inv_mul_cancel nonzero
    grind
  rw [val]
  exact ⟨pos,sol⟩

theorem Physical.sol (ok : Physical H xs p t) (nd : xs.Nodup)
    (norm : normalized p xs) (hr : 0 ≤ r) :
    Solves H xs p t r (mean H xs p t r) :=
  ((ok.uniqueMean nd norm hr).2 _).mpr rfl

/-- No determinant data, signed enumeration, solvability hypothesis or
a priori derivative formula for the mean is required. -/
theorem instantaneous (H : Mat R) (hH : ∀ i j, Good (H i j))
    (xs : List Nat) (nd : xs.Nodup)
    (p : Nat → R → R) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (ρ : R) (hρ : 0 < ρ) (ok : ∀ t, 0 ≤ t → t < ρ → Physical H xs p t)
    (nc : ∃ r, 0 < r ∧ mean H xs p 0 r ≠ mean H xs p 0 0) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      LocalMin (mean H xs p) t r → 3 ≤ xs.length ∧ r^(xs.length-2) ≤ K*t := by
  have o := ok 0 (by grind) hρ
  apply globalBound H hH xs nd _ (signed R xs nd) (validTerms R xs nd) p hp norm
    (o.nonsingular nd (by grind)) _ ρ hρ
  · intro t r ht a hr _
    exact (ok t ht a).sol nd norm hr
  · obtain ⟨r,hr,ne⟩ := nc
    exact ⟨r,hr,ne,o.nonsingular nd (by grind),o.sol nd norm (by grind)⟩

theorem delay (H : Mat R) (hH : ∀ i j, Good (H i j))
    (xs : List Nat) (nd : xs.Nodup)
    (p : Nat → R → R) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (ρ : R) (hρ : 0 < ρ) (ok : ∀ t, 0 ≤ t → t < ρ → Physical H xs p t)
    (h : R → R) (hh : Good h) (pos : 0 < h 0) :
    ∃ δ K : R, 0 < δ ∧ 0 < K ∧ ∀ t r : R, 0 ≤ t → t < δ → 0 < r → r < δ →
      LocalMin (Delay.paid h (mean H xs p)) t r →
        2 ≤ xs.length ∧ r^(xs.length-1) ≤ K*t := by
  have o := ok 0 (by grind) hρ
  apply Delay.firstStepBound H hH xs nd _ (signed R xs nd) (validTerms R xs nd) p hp norm
    (o.nonsingular nd (by grind)) h hh pos (Permutations.unit R xs nd) _ ρ hρ
  intro t r ht a hr _
  exact (ok t ht a).sol nd norm hr

theorem minimumSize (H : Mat R) (hH : ∀ i j, Good (H i j))
    (xs : List Nat) (nd : xs.Nodup)
    (p : Nat → R → R) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (t : R) (ok : Physical H xs p t)
    (m : R) (lower : ∀ r, 0 ≤ r → m ≤ mean H xs p t r)
    (witness : ∃ r, 0 ≤ r ∧ mean H xs p t r ≠ m)
    (rates : List R) (distinct : rates.Nodup)
    (optimal : ∀ r ∈ rates, 0 < r ∧ mean H xs p t r = m)
    (z : Nat) (endpoint : z = 0 ∨ (z = 1 ∧ mean H xs p t 0 = m)) :
    2*rates.length + z + 1 ≤ xs.length := by
  apply Minimal.states H hH xs nd _ (signed R xs nd) (validTerms R xs nd) p hp norm
    t (mean H xs p t) (fun _ hr => ok.sol nd norm hr) m lower _ rates distinct _ z endpoint
  · obtain ⟨r,hr,e⟩ := witness
    exact ⟨r,hr,e,ok.nonsingular nd hr⟩
  · intro r hr
    obtain ⟨pos,val⟩ := optimal r hr
    exact ⟨pos,val,ok.nonsingular nd (by grind)⟩

#print axioms Physical.uniqueMean
#print axioms instantaneous
#print axioms delay
#print axioms minimumSize
end FiniteChain
