import Std
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Moments
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Sum on the half-open initial interval [0,k). -/
def partialSum (f : Nat → R) : Nat → R
  | 0 => 0
  | k+1 => partialSum f k + f k

/-- Signed normalized derivatives of -g'-g² in terms of
    g j x = (-1)^j g^(j)(x)/j!. -/
def J (g : Nat → R → R) (j : Nat) (x : R) :=
  ((j+1:Nat):R)*g (j+1) x -
    partialSum (fun i => g i x * g (j-i) x) (j+1)

def Decreasing (g : Nat → R → R) (n : Nat) (b : R) : Prop :=
  ∀ i, i ≤ n → ∀ x y, 0 < x → x ≤ y → y ≤ b → 0 ≤ g i y ∧ g i y ≤ g i x

/-- The last node x n is the evaluation point b. -/
structure Nodes (F : Nat → R → R) (n : Nat) (b : R) (x : Nat → R) : Prop where
  pos : 0 < x 0
  last : x n = b
  mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j
  zero : ∀ j, j < n → F j (x j) = 0

theorem cast_nn (n : Nat) : 0 ≤ (n:R) := by
  induction n with
  | zero => rw [Semiring.natCast_zero]; grind
  | succ n h => rw [Semiring.natCast_succ]; have := zero_lt_one (R:=R); grind

theorem cast_pos (n : Nat) : 0 < ((n+1:Nat):R) := by
  rw [Semiring.natCast_succ]
  have := cast_nn (R:=R) n
  have := zero_lt_one (R:=R)
  grind

theorem power_pos {t : R} (h : 0 < t) (n : Nat) : 0 < t^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact zero_lt_one
  | succ n h' => rw [Semiring.pow_succ]; exact mul_pos h' h

theorem sum_bound {f : Nat → R} {k : Nat} {B : R}
    (h : ∀ i, i < k → f i ≤ B) : partialSum f k ≤ (k:R)*B := by
  induction k with
  | zero => rw [partialSum,Semiring.natCast_zero]; grind
  | succ k ih =>
    have a := h k (by omega)
    have c := ih (fun i hi => h i (by omega))
    rw [partialSum,Semiring.natCast_succ]
    grind

variable {g : Nat → R → R} {n : Nat} {x : Nat → R} {b U : R}

theorem step {j : Nat} {y : R}
    (h : J g j y = 0)
    (prev : ∀ i, i ≤ j → 0 ≤ g i y ∧ g i y ≤ U^(i+1)) :
    g (j+1) y ≤ U^(j+2) := by
  have ub : partialSum (fun i => g i y * g (j-i) y) (j+1) ≤
      ((j+1:Nat):R)*U^(j+2) := by
    apply sum_bound
    intro i hi
    obtain ⟨a,c⟩ := prev i (by omega)
    obtain ⟨d,e⟩ := prev (j-i) (by omega)
    have t := mul_le_mul_of_nonneg_right c d
    have v := mul_le_mul_of_nonneg_left e (show 0 ≤ U^(i+1) by grind)
    have eq : U^(i+1)*U^(j-i+1) = U^(j+2) := by
      rw [← Semiring.pow_add,show i+1+(j-i+1)=j+2 by omega]
    exact le_trans t (le_trans v (by rw [eq]; exact le_refl _))
  unfold J at h
  apply (mul_le_mul_iff_of_pos_left (cast_pos (R:=R) j)).mp
  grind

/-- The convolution controls each moment at every point after its
    corresponding node, even for repeated nodes. -/
theorem upper (h : Nodes (J g) n b x) (d : Decreasing g n b)
    (init : g 0 (x 0) ≤ U) : g n b ≤ U^(n+1) := by
  have bounds : ∀ j, j ≤ n → ∀ i, i ≤ j →
      0 ≤ g i (x j) ∧ g i (x j) ≤ U^(i+1) := by
    intro j
    induction j with
    | zero =>
      intro hj i hi
      have y := h.mono 0 n (by omega) (by omega)
      rw [h.last] at y
      have u := (d 0 hj _ _ h.pos (le_refl _) y).1
      rw [show i=0 by omega,Semiring.pow_succ,Semiring.pow_zero]
      grind
    | succ j ih =>
      intro hj i hi
      have y := h.mono (j+1) n hj (by omega)
      rw [h.last] at y
      have z := h.mono 0 j (by omega) (by omega)
      have a := d i (by omega) _ _ (lt_of_lt_of_le h.pos z)
        (h.mono j (j+1) (by omega) hj) y
      refine ⟨a.1,le_trans a.2 ?_⟩
      by_cases k : i ≤ j
      · exact (ih (by omega) i k).2
      rw [show i=j+1 by omega]
      exact step (h.zero j hj) (ih (by omega))
  have u := (bounds n (by omega) n (by omega)).2
  rw [h.last] at u
  exact u
end Moments
