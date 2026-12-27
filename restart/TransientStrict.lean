import TransientSolve
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered FirstStep
namespace Transient
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {xs : List Nat} {a : Nat} {A : Matrix R} {x y : Nat → R}

def shift (A : Matrix R) (r : R) : Matrix R :=
  fun i j => A i j + r*(if i = j then 1 else 0)

def Row (xs : List Nat) (A : Matrix R) := ∀ i ∈ xs, 0 ≤ act xs A (fun _ => 1) i

theorem actShift (nd : xs.Nodup) (A : Matrix R) (r : R) (x : Nat → R)
    (i : Nat) (hi : i ∈ xs) :
    act xs (shift A r) x i = act xs A x i + r*x i := by
  let f := fun j => x j*A i j
  let g := fun j => r*x j*(if i=j then 1 else 0)
  have e : act xs (shift A r) x i = total xs (fun j => f j+g j) := by
    apply congrTotal
    intro j _; unfold shift f g; grind
  rw [e,plus,single xs nd i hi g]
  · simp only [g,if_true]; unfold act f; grind
  · intro j _ ne; simp only [g,if_neg (Ne.symm ne)]; grind

theorem worksShift (nd : xs.Nodup) (w : Works xs A) {r : R} (hr : 0 ≤ r) :
    Works xs (shift A r) := by
  obtain ⟨off,u,hu⟩ := w
  constructor
  · intro i hi j hj ne
    have := off i hi j hj ne
    simp only [shift,if_neg ne]; grind
  · refine ⟨u,?_⟩
    intro i hi
    rw [actShift nd _ _ _ _ hi]
    obtain ⟨a,b⟩ := hu i hi
    have := mul_nonneg hr (show 0 ≤ u i by grind)
    grind

theorem minOn (xs : List Nat) (f : Nat → R) (P : Nat → Prop)
    (existsP : ∃ i ∈ xs, P i) :
    ∃ i ∈ xs, P i ∧ ∀ j ∈ xs, P j → f i ≤ f j := by
  induction xs with
  | nil => simp at existsP
  | cons a xs ih =>
    by_cases h : ∃ i ∈ xs, P i
    · obtain ⟨i,hi,p,m⟩ := ih h
      by_cases k : P a ∧ f a < f i
      · refine ⟨a,by simp,k.1,?_⟩
        intro j hj pj
        rcases List.mem_cons.mp hj with e|q
        · grind
        have := m _ q pj
        grind
      refine ⟨i,by simp [hi],p,?_⟩
      intro j hj pj
      rcases List.mem_cons.mp hj with e|q
      · grind
      exact m j q pj
    obtain ⟨i,hi,p⟩ := existsP
    have e : i = a := (List.mem_cons.mp hi).resolve_right (fun m => h ⟨i,m,p⟩)
    refine ⟨i,hi,p,?_⟩
    intro j hj pj
    have := (List.mem_cons.mp hj).resolve_right (fun m => h ⟨j,m,pj⟩)
    grind

theorem eachZero (f : Nat → R) (xs : List Nat)
    (h : ∀ j ∈ xs, f j ≤ 0) (z : 0 ≤ total xs f) :
    ∀ j ∈ xs, f j = 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have t := h i (by simp)
    have k : ∀ j ∈ xs, f j ≤ 0 := fun j hj => h j (List.mem_cons.mpr (.inr hj))
    have := nonpos xs f k
    rw [total] at z
    intro j hj
    rcases List.mem_cons.mp hj with e|m
    · grind
    exact ih k (by grind) j m

/-- A zero coordinate of v would have a zero row sum and could only
    connect to zero coordinates. Minimize the potential on that set. -/
theorem noZeros (w : Works xs A) (row : Row xs A)
    (nn : ∀ i ∈ xs, 0 ≤ x i)
    (id : ∀ i ∈ xs, x i = 0 → act xs A x i = act xs A (fun _ => 1) i) :
    ∀ i ∈ xs, 0 < x i := by
  intro k hk
  apply Classical.byContradiction
  intro bad
  have h := nn _ hk
  obtain ⟨off,u,hu⟩ := w
  obtain ⟨i,hi,z,m⟩ := minOn xs u (fun j => x j = 0) ⟨k,hk,by grind⟩
  have e := id i hi z
  have bound : ∀ j ∈ xs, x j*A i j ≤ 0 := by
    intro j hj
    by_cases eq : i = j
    · subst j; rw [z]; grind
    exact mul_nonpos_of_nonneg_of_nonpos (nn _ hj) (off i hi j hj eq)
  have nn' : 0 ≤ act xs A x i := by rw [e]; exact row i hi
  have zero := eachZero _ _ bound nn'
  have row0 : act xs A (fun _ => 1) i = 0 := by
    have s : act xs A x i ≤ 0 := nonpos _ _ bound
    grind
  have cut : act xs A (fun j => u j-u i*1) i ≤ 0 := by
    apply nonpos
    intro j hj
    by_cases eq : i = j
    · subst j; grind
    by_cases h0 : x j = 0
    · have := m j hj h0
      exact mul_nonpos_of_nonneg_of_nonpos (by grind) (off i hi j hj eq)
    have az : A i j = 0 := by have := zero j hj; grind
    rw [az]; grind
  have key := actLin xs A u (fun _ => 1) (u i) i
  rw [row0] at key
  rw [key] at cut
  have := (hu i hi).2
  grind

theorem strict (nd : xs.Nodup) (w : Works xs A) (row : Row xs A)
    {r : R} (hr : 0 ≤ r) (eq : ∀ i ∈ xs, act xs (shift A r) x i = 1) :
    ∀ i ∈ xs, r*x i < 1 := by
  let y := fun j => 1-r*x j
  have rel : ∀ i ∈ xs, act xs (shift A r) y i = act xs A (fun _ => 1) i := by
    intro i hi
    unfold y
    rw [actLin xs _ (fun _ => 1) x,eq i hi,actShift nd _ _ _ i hi]
    grind
  have nn : ∀ i ∈ xs, 0 ≤ y i := by
    apply comparison nd (worksShift nd w hr)
    intro i hi
    rw [rel i hi]
    exact row i hi
  have z : ∀ i ∈ xs, y i = 0 → act xs A y i = act xs A (fun _ => 1) i := by
    intro i hi hy
    have e := rel i hi
    rw [actShift nd _ _ _ _ hi,hy] at e
    grind
  intro i hi
  have t := noZeros w row nn z i hi
  unfold y at t
  grind
#print axioms strict
end Transient
