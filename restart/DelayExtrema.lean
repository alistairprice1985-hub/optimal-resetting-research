import ChainDerivative

open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree FirstStep
open Lean.Grind.Field.IsOrdered Transient Permutations Critical
namespace FiniteChain
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f u : R → R} {n : Nat} {c : R}

theorem extendSeries (h : Minimal.Series n f) : Minimal.Series (n+1) f := by
  induction h with
  | zero =>
    have e : (fun _ : R => (0:R)) = fun x => 0+x*0 := by funext; grind
    rw [e]
    exact .step 0 .zero
  | step a _ ih => exact .step a ih

theorem productPaid (h : Form true n u) (pos : 0 < n) (hc : 0 < c) :
    Form true (n+1) (fun x => (1+x*c)*u x) := by
  have scale : Form true n (fun x => c*u x) := by
    clear pos
    induction h with
    | zero =>
      have e : (fun x : R => c*0) = (fun _ => 0) := by funext; grind
      rw [e]
      exact .zero
    | @step n u a ha _ ih =>
      have e : (fun x => c*(a+x*u x)) = (fun x => c*a+x*(c*u x)) := by funext; grind
      rw [e]
      exact .step (fun _ => mul_pos hc (ha rfl)) ih
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x => (1+x*c)*u x) = (fun x => u x+x*(c*u x)) := by funext; grind
    rw [e]
    exact Coeff.merge h scale

/-- The positive leading term survives any subtraction of lower degree. -/
theorem excess (hf : Minimal.Series n f) (hu : Form true (n+1) u) (c : R) :
    ∃ d X : R, 0 < d ∧ 1 ≤ X ∧ ∀ x, X ≤ x → d+c*f x ≤ u x := by
  induction hf generalizing u with
  | zero =>
    obtain ⟨a,rfl⟩ := hu.const
    have := (hu.sign 0 (by grind)).2 (by decide)
    exact ⟨a,1,by grind,by grind,by intros; grind⟩
  | @step n f a hf ih =>
    cases hu with
    | @step _ u b hb hu =>
      obtain ⟨d,X,hd,hX,dom⟩ := ih hu
      let T := (1+c*a-b)*d⁻¹
      obtain ⟨Y,yX,yT⟩ : ∃ Y, X ≤ Y ∧ T ≤ Y := by
        by_cases h : X ≤ T
        · exact ⟨T,h,by grind⟩
        · exact ⟨X,by grind,by grind⟩
      refine ⟨1,Y,zero_lt_one,by grind,?_⟩
      intro x hx
      have w := mul_le_mul_of_nonneg_right (show T ≤ x by grind) (show 0 ≤ d by grind)
      have id : T*d = 1+c*a-b := by
        unfold T
        have := Field.inv_mul_cancel (show d ≠ 0 by grind)
        grind
      have q := mul_le_mul_of_nonneg_left (dom x (by grind)) (show 0 ≤ x by grind)
      grind

theorem notConstantPaid (hf : Minimal.Series n f) (hu : Form true (n+1) u)
    (pf : ∀ x, 0 ≤ x → 0 < f x) :
    ∃ x, 0 < x ∧ u x/f x ≠ u 0/f 0 := by
  obtain ⟨d,x,hd,hx,v⟩ := excess hf hu (u 0/f 0)
  refine ⟨x,by grind,?_⟩
  intro he
  have h := denom (x:=u x) (pf x (by grind))
  rw [he] at h
  have := v x (by grind)
  grind

variable {H : Mat R} {xs : List Nat} {p : Nat → R → R} {t : R}

def withDelay (H : Mat R) (xs : List Nat) (p : Nat → R → R) (t h x : R) :=
  (1+x*h) * B H xs (terms R xs) p t x / A H xs (terms R xs) p t x

theorem withDelay_eq (h x : R) :
    withDelay H xs p t h x = (1+x*h)*mean H xs p t x := by
  unfold withDelay mean
  simp only [Field.div_eq_mul_inv]
  grind

/-- A positive delay adds one to the derivative zero budget. -/
theorem delayedCritical (hc : CompleteUnit R) (H : Mat R) (hH : ∀ i j, Good (H i j))
    (xs : List Nat) (nd : xs.Nodup)
    (p : Nat → R → R) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (t : R) (ok : Physical H xs p t) (h : R) (hh : 0 < h) :
    ∃ D : R → R, (∀ x, 0 ≤ x → HasDerivative (withDelay H xs p t h) x (D x)) ∧
      ∀ n, Zeros D (Nonneg R) n → n+1 ≤ xs.length := by
  have f := Minimal.freeze (degree H hH xs nd _ (validTerms R xs nd) p hp norm).2 t
  have u := productPaid (ok.denominator nd norm) (lengthPositive norm) hh
  have a : ∀ x, 0 ≤ x → 0 < A H xs (terms R xs) p t x := fun _ hr => ok.positiveA nd norm hr
  exact reciprocal hc (extendSeries f) u a (notConstantPaid f u a)

theorem delayedLocalMinima (hc : CompleteUnit R) (H : Mat R) (hH : ∀ i j, Good (H i j))
    (xs : List Nat) (nd : xs.Nodup)
    (p : Nat → R → R) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (t : R) (ok : Physical H xs p t) (h : R) (hh : 0 < h)
    (rates : List R) (ord : rates.Pairwise (· < ·))
    (mins : ∀ x ∈ rates, 0 < x ∧ Critical.LocalMin (withDelay H xs p t h) x)
    (z : Nat) (endpoint : z = 0 ∨ (z = 1 ∧ Critical.LocalMin (withDelay H xs p t h) 0)) :
    2*rates.length+z ≤ xs.length := by
  have f := Minimal.freeze (degree H hH xs nd _ (validTerms R xs nd) p hp norm).2 t
  have u := productPaid (ok.denominator nd norm) (lengthPositive norm) hh
  have a : ∀ x, 0 ≤ x → 0 < A H xs (terms R xs) p t x := fun _ hr => ok.positiveA nd norm hr
  apply Critical.localMinima hc (extendSeries f) u (withDelay H xs p t h) _ _
    (notConstantPaid f u a) rates ord mins z endpoint
  · intro x hx
    rw [withDelay_eq]
    have := mul_nonneg hx (show 0 ≤ h by grind)
    exact mul_pos (by have := zero_lt_one (R:=R); grind) (ok.uniqueMean nd norm hx).1
  · intro x hx
    let U := (1+x*h) * B H xs (terms R xs) p t x
    let F := A H xs (terms R xs) p t x
    have up : 0 < U := (u.sign x hx).2 (by omega)
    have fp : 0 < F := a x hx
    change F/U = (U/F)⁻¹
    have m : F/U * (U/F) = 1 := by
      simp only [Field.div_eq_mul_inv]
      have e := Field.inv_mul_cancel (show U ≠ 0 by grind)
      have e' := Field.mul_inv_cancel (show F ≠ 0 by grind)
      grind
    have k : U/F ≠ 0 := by intro e; rw [e] at m; have := zero_lt_one (R:=R); grind
    have := Field.mul_inv_cancel k
    grind

#print axioms delayedCritical
#print axioms delayedLocalMinima
end FiniteChain
