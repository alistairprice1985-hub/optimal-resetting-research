import Transient
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered FirstStep
namespace Transient
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {xs : List Nat} {a : Nat} {A : Matrix R} {x y : Nat → R}

theorem agree (h : ∀ j ∈ xs, x j = y j) (A : Matrix R) (i : Nat) :
    act xs A x i = act xs A y i := by
  apply congrTotal
  intro j hj; rw [h j hj]

theorem actLin (xs : List Nat) (A : Matrix R) (x y : Nat → R) (c : R) (i : Nat) :
    act xs A (fun j => x j - c*y j) i = act xs A x i - c*act xs A y i := by
  induction xs with
  | nil => simp only [act,total]; grind
  | cons j xs ih => simp only [act,total] at *; grind

theorem solve (nd : xs.Nodup) (w : Works xs A) (b : Nat → R) :
    ∃ x, ∀ i ∈ xs, act xs A x i = b i := by
  induction xs generalizing A b with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons a xs ih =>
    have ha := pivot nd w
    have h := reduce nd w
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨x,hx⟩ := ih nd h (fun i => b i - A i a*(A a a)⁻¹*b a)
    let y := fun i => if i = a then (b a-act xs A x a)*(A a a)⁻¹ else x i
    have same : ∀ i ∈ xs, y i = x i := by
      intro i hi
      have ne : i ≠ a := by intro e; subst i; contradiction
      simp [y,ne]
    have first : act (a::xs) A y a = b a := by
      change y a * A a a + act xs A y a = b a
      rw [agree same]
      simp only [y,if_true]
      have := Field.inv_mul_cancel (a:=A a a) (by grind)
      grind
    refine ⟨y,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with e|m
    · subst i; exact first
    have z := eliminate xs A a y i ha
    rw [agree same,hx i m,first] at z
    grind

theorem comparison (nd : xs.Nodup) (w : Works xs A)
    (hx : ∀ i ∈ xs, 0 ≤ act xs A x i) : ∀ i ∈ xs, 0 ≤ x i := by
  induction xs generalizing A with
  | nil => simp
  | cons a xs ih =>
    have ha := pivot nd w
    have h := reduce nd w
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have sub : ∀ i ∈ xs, i ∈ a::xs := fun _ m => List.mem_cons.mpr (.inr m)
    have first := hx a (by simp)
    have rest : ∀ i ∈ xs, 0 ≤ x i := by
      apply ih nd h
      intro i hi
      rw [eliminate xs A a x i ha]
      have s := hx i (sub _ hi)
      have z := w.1 i (sub _ hi) a (by simp) (by intro e; subst i; contradiction)
      have iv := inv_pos_iff.mpr ha
      have k := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg z (show 0 ≤ (A a a)⁻¹ by grind)) first
      grind
    intro i hi
    rcases List.mem_cons.mp hi with e|m
    · subst i
      have tail : act xs A x a ≤ 0 := by
        apply nonpos
        intro j hj
        exact mul_nonpos_of_nonneg_of_nonpos (rest _ hj)
          (w.1 a (by simp) j (sub _ hj) (by intro e; subst j; contradiction))
      change 0 ≤ x a*A a a + act xs A x a at first
      apply (mul_le_mul_iff_of_pos_right ha).mp; grind
    exact rest _ m

theorem unique (nd : xs.Nodup) (w : Works xs A)
    (eq : ∀ i ∈ xs, act xs A x i = act xs A y i) :
    ∀ i ∈ xs, x i = y i := by
  have side : ∀ u v : Nat → R, (∀ i ∈ xs, act xs A u i = act xs A v i) →
      ∀ i ∈ xs, 0 ≤ u i - 1*v i := by
    intro u v h
    apply comparison (x:=fun i => u i - 1*v i) nd w
    intro i hi
    rw [actLin,h i hi]; grind
  intro i hi
  have := side x y eq i hi
  have := side y x (fun j m => (eq j m).symm) i hi
  grind

theorem positive (nd : xs.Nodup) (w : Works xs A)
    (hx : ∀ i ∈ xs, 0 < act xs A x i) : ∀ i ∈ xs, 0 < x i := by
  have nn := comparison nd w (x:=x) (fun i hi => by have := hx i hi; grind)
  intro i hi
  have h := nn _ hi
  by_cases pos : 0 < x i
  · exact pos
  have z : x i = 0 := by grind
  have bound : act xs A x i ≤ 0 := by
    apply nonpos
    intro j hj
    by_cases e : i = j
    · subst j; rw [z]; grind
    exact mul_nonpos_of_nonneg_of_nonpos (nn j hj) (w.1 i hi j hj e)
  have := hx i hi
  grind
#print axioms solve
#print axioms unique
#print axioms positive
end Transient
