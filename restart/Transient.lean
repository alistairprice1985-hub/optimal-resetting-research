import FirstStep
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered FirstStep
namespace Transient
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

abbrev Matrix (R : Type) := Nat → Nat → R

def act (xs : List Nat) (A : Matrix R) (x : Nat → R) (i : Nat) :=
  FirstStep.total xs (fun j => x j * A i j)

def Works (xs : List Nat) (A : Matrix R) :=
  (∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → A i j ≤ 0) ∧
  ∃ u : Nat → R, ∀ i ∈ xs, 0 < u i ∧ 0 < act xs A u i

def schur (A : Matrix R) (a i j : Nat) := A i j - A i a * (A a a)⁻¹ * A a j
variable {xs : List Nat} {a : Nat} {A : Matrix R} {x y : Nat → R}

theorem nonpos (xs : List Nat) (f : Nat → R) (h : ∀ i ∈ xs, f i ≤ 0) :
    total xs f ≤ 0 := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih =>
    have := h i (by simp)
    have := ih (fun j m => h _ (List.mem_cons.mpr (.inr m)))
    rw [total]; grind

theorem nonneg (xs : List Nat) (f : Nat → R) (h : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ total xs f := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih =>
    have := h i (by simp)
    have := ih (fun j m => h _ (List.mem_cons.mpr (.inr m)))
    rw [total]; grind

theorem pivot (nd : (a::xs).Nodup) (w : Works (a::xs) A) : 0 < A a a := by
  obtain ⟨off,u,hu⟩ := w
  obtain ⟨ua,ha⟩ := hu a (by simp)
  have hn := (List.nodup_cons.mp nd).1
  have ht : act xs A u a ≤ 0 := by
    apply nonpos
    intro j m
    have k : j ∈ a::xs := List.mem_cons.mpr (.inr m)
    have h := (hu j k).1
    exact mul_nonpos_of_nonneg_of_nonpos (by grind)
      (off a (by simp) j k (by intro e; subst j; contradiction))
  change 0 < u a*A a a + act xs A u a at ha
  apply (mul_lt_mul_iff_of_pos_left ua).mp
  grind

theorem actSchur (xs : List Nat) (A : Matrix R) (a : Nat) (x : Nat → R) (i : Nat) :
    act xs (schur A a) x i =
      act xs A x i - (A i a*(A a a)⁻¹)*act xs A x a := by
  induction xs with
  | nil => simp only [act,total]; grind
  | cons j xs ih =>
    simp only [act,total,schur] at *
    grind

theorem eliminate (xs : List Nat) (A : Matrix R) (a : Nat) (x : Nat → R) (i : Nat)
    (ha : 0 < A a a) : act xs (schur A a) x i =
      act (a::xs) A x i - (A i a*(A a a)⁻¹)*act (a::xs) A x a := by
  rw [actSchur]
  have k : A i a*(A a a)⁻¹*(x a*A a a) = x a*A i a := by
    have h := Field.inv_mul_cancel (a:=A a a) (by grind)
    calc
      _ = (x a*A i a)*((A a a)⁻¹*A a a) := by grind
      _ = _ := by rw [h]; grind
  change _ = (x a*A i a+act xs A x i) - (A i a*(A a a)⁻¹)*(x a*A a a + act xs A x a)
  grind

theorem reduce (nd : (a::xs).Nodup) (w : Works (a::xs) A) : Works xs (schur A a) := by
  have ha := pivot nd w
  have iv := inv_pos_iff.mpr ha
  obtain ⟨off,u,hu⟩ := w
  have no := (List.nodup_cons.mp nd).1
  have m : ∀ j ∈ xs, j ∈ a::xs := fun _ h => List.mem_cons.mpr (.inr h)
  have k : ∀ i ∈ xs, A i a*(A a a)⁻¹ ≤ 0 := by
    intro i hi
    exact mul_nonpos_of_nonpos_of_nonneg
      (off i (m i hi) a (by simp) (by intro h; subst i; contradiction)) (by grind)
  constructor
  · intro i hi j hj ne
    have q := off a (by simp) j (m j hj) (by intro h; subst j; contradiction)
    have s := mul_le_mul_of_nonpos_left q (k i hi)
    have := off i (m i hi) j (m j hj) ne
    unfold schur; grind
  · refine ⟨u,?_⟩
    intro i hi
    obtain ⟨p,r⟩ := hu i (m i hi)
    have t := (hu a (by simp)).2
    have := mul_nonpos_of_nonpos_of_nonneg (k i hi) (show 0 ≤ act (a::xs) A u a by grind)
    rw [eliminate xs A a u i ha]
    grind
end Transient
