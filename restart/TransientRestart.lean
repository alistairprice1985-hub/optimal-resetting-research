import TransientStrict
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered FirstStep
namespace Transient
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {xs : List Nat} {a : Nat} {A : Matrix R} {x y : Nat → R}

def avg (xs : List Nat) (p x : Nat → R) := total xs (fun i => p i*x i)

def reset (A : Matrix R) (p : Nat → R) (r : R) : Matrix R :=
  fun i j => shift A r i j - r*p j

theorem avgPos (p x : Nat → R) (norm : avg xs p (fun _ => 1) = 1)
    (pn : ∀ i ∈ xs, 0 ≤ p i) (px : ∀ i ∈ xs, 0 < x i) : 0 < avg xs p x := by
  have h : ∀ i ∈ xs, 0 ≤ p i*x i := fun i m =>
    mul_nonneg (pn _ m) (by have := px _ m; grind)
  apply Classical.byContradiction
  intro bad
  have v : total xs (fun i => -(p i*x i)) = 0 := by
    have e : total xs (fun i => -(p i*x i)) = (-1)*avg xs p x := by
      unfold avg
      rw [←scale]
      apply congrTotal
      intros; grind
    have lo : 0 ≤ avg xs p x := nonneg _ _ h
    rw [e]; grind
  have each := eachZero (fun i => -(p i*x i)) xs
    (fun i m => by have := h i m; grind) (by rw [v]; grind)
  have z : avg xs p (fun _ => 1) = 0 := by
    apply vanish
    intro i m
    have := each i m
    have := px i m
    grind
  have := zero_lt_one (R:=R)
  grind

theorem avgLin (xs : List Nat) (p x y : Nat → R) (r : R) :
    avg xs p (fun j => x j-r*y j) = avg xs p x - r*avg xs p y := by
  induction xs with
  | nil => simp only [avg,total]; grind
  | cons i xs ih => simp only [avg,total] at *; grind

theorem actReset (xs : List Nat) (A : Matrix R) (p x : Nat → R) (r : R) (i : Nat) :
    act xs (reset A p r) x i = act xs (shift A r) x i - r*avg xs p x := by
  induction xs with
  | nil => simp only [act,avg,total]; grind
  | cons j xs ih => simp only [act,avg,total,reset] at *; grind

theorem worksReset (nd : xs.Nodup) (w : Works xs A) (row : Row xs A)
    {p : Nat → R} (norm : avg xs p (fun _ => 1) = 1)
    (pn : ∀ i ∈ xs, 0 ≤ p i) {r : R} (hr : 0 ≤ r) :
    Works xs (reset A p r) := by
  have k := worksShift nd w hr
  obtain ⟨x,hx⟩ := solve nd k (fun _ => 1)
  have px := positive nd k (x:=x) (fun i hi => by rw [hx i hi]; exact zero_lt_one)
  have margin := strict nd w row hr hx
  have mp := avgPos p (fun i => 1-r*x i) norm pn
    (fun i hi => by have := margin i hi; grind)
  rw [avgLin xs p (fun _ => 1) x r,norm] at mp
  constructor
  · intro i hi j hj ne
    have := k.1 i hi j hj ne
    have := mul_nonneg hr (pn j hj)
    unfold reset
    grind
  · refine ⟨x,?_⟩
    intro i hi
    rw [actReset,hx i hi]
    exact ⟨px _ hi,mp⟩

theorem equiv (H : Degree.Mat R) (xs : List Nat) (p : Nat → R → R) (t r M : R) :
    Solves H xs p t r M ↔
    ∃ x : Nat → R, avg xs (fun i => p i t) x = M ∧
      ∀ i ∈ xs, act xs (reset (fun i j => H i j t) (fun j => p j t) r) x i = 1 := by
  constructor
  · rintro ⟨x,av,e⟩
    refine ⟨x,av,?_⟩
    intro i hi
    rw [actReset]
    change total xs (fun j => x j*L H i j t r) - r * total xs (fun j => p j t * x j) = 1
    rw [e i hi,av]; grind
  · rintro ⟨x,av,e⟩
    refine ⟨x,av,?_⟩
    intro i hi
    have b := e i hi
    rw [actReset,av] at b
    change act xs (shift (fun i j => H i j t) r) x i = _
    grind

/-- Existence, positivity and uniqueness of the first-step mean for
    every nonnegative finite restart rate. -/
theorem resolved (nd : xs.Nodup) (H : Degree.Mat R) (p : Nat → R → R) (t r : R)
    (w : Works xs (fun i j => H i j t)) (row : Row xs (fun i j => H i j t))
    (norm : Degree.normalized p xs) (pn : ∀ i ∈ xs, 0 ≤ p i t) (hr : 0 ≤ r) :
    ∃ M : R, 0 < M ∧ ∀ m, Solves H xs p t r m ↔ m = M := by
  have s : avg xs (fun i => p i t) (fun _ => 1) = 1 := by
    have e := norm t
    rw [blendTotal] at e
    exact e
  have k := worksReset nd w row s pn hr
  obtain ⟨x,hx⟩ := solve nd k (fun _ => 1)
  have px := positive nd k (x:=x) (fun i hi => by rw [hx i hi]; exact zero_lt_one)
  refine ⟨_,avgPos _ x s pn px,?_⟩
  intro m
  rw [equiv]
  constructor
  · rintro ⟨y,av,e⟩
    have same := unique nd k (x:=y) (y:=x) (fun i hi => (e i hi).trans (hx i hi).symm)
    rw [←av]
    apply congrTotal
    intro j hj
    rw [same j hj]
  · rintro rfl
    exact ⟨x,rfl,hx⟩

#print axioms worksReset
#print axioms resolved
end Transient
