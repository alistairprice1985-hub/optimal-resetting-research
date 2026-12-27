import Std
/- Three-block obstruction for positive integer weights. Scaling rational weights
   by a common denominator leaves the strict comparison unchanged. -/
namespace Blocks

def total (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total w n + w n

theorem compare (a b : Nat → Nat) (n : Nat) (h : ∀ i, i < n → a i ≤ b i) :
    total a n ≤ total b n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem scale (a : Nat → Nat) (k n : Nat) :
    total (fun i => a i * k) n = total a n * k := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.add_mul]

variable (w : Nat → Nat) (N : Nat)
  (pos : ∀ i, i < N → 0 < w i)
  (lc : ∀ i, i+2 < N → w i * w (i+2) ≤ w (i+1) * w (i+1))
include pos lc

theorem ratio (i j : Nat) (hij : i ≤ j) (hj : j+1 < N) :
    w i * w (j+1) ≤ w (i+1) * w j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            exact Nat.le_of_eq (Nat.mul_comm _ _)
  | succ j ih =>
    by_cases h : i = j+1
    · subst i
      exact Nat.le_of_eq (Nat.mul_comm _ _)
    apply Nat.le_of_mul_le_mul_right _ (pos j (by omega))
    calc
      _ = w i * (w j * w (j+2)) := by ac_rfl
      _ ≤ w i * (w (j+1) * w (j+1)) := Nat.mul_le_mul_left _ (lc j hj)
      _ = (w i * w (j+1)) * w (j+1) := by ac_rfl
      _ ≤ (w (i+1) * w j) * w (j+1) :=
          Nat.mul_le_mul_right _ (ih (by omega) (by omega))
      _ = _ := by ac_rfl

theorem shift (i j d : Nat) (hij : i ≤ j) (hj : j+d < N) :
    w i * w (j+d) ≤ w (i+d) * w j := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    apply Nat.le_of_mul_le_mul_right _ (pos (j+d) (by omega))
    calc
      _ = (w i * w (j+d)) * w (j+d+1) := by ac_rfl
      _ ≤ (w (i+d) * w j) * w (j+d+1) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = (w (i+d) * w (j+d+1)) * w j := by ac_rfl
      _ ≤ (w (i+d+1) * w (j+d)) * w j :=
        Nat.mul_le_mul_right _ (ratio w N pos lc (i+d) (j+d) (by omega) hj)
      _ = _ := by ac_rfl

omit pos lc in
theorem obstruction (d : Nat) (hp : ∀ i, i < 3*d → 0 < w i)
    (dip : total (fun i => w (i+d)) d * total (fun i => w (i+d)) d <
      total w d * total (fun i => w (i+d+d)) d) :
    ∃ i, i+2 < 3*d ∧ w (i+1) * w (i+1) < w i * w (i+2) := by
  apply Classical.byContradiction
  intro h
  have good : ∀ i, i+2 < 3*d → w i * w (i+2) ≤ w (i+1) * w (i+1) := by
    intro i hi
    exact Nat.le_of_not_lt (fun hn => h ⟨i, hi, hn⟩)
  apply Nat.not_le.mpr dip
  rw [← scale, ← scale]
  apply compare
  intro i hi
  rw [Nat.mul_comm, Nat.mul_comm (w (i+d)), ← scale, ← scale]
  apply compare
  intro j hj
  rw [Nat.mul_comm, Nat.mul_comm (w (j+d))]
  exact shift w (3*d) hp good i (j+d) d (by omega) (by omega)

#print axioms obstruction
end Blocks
