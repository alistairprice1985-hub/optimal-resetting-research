import CountWeights
import CountRolle
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

variable {S m : Nat → R → R}

def Scaled (y x : Nat → R) (n : Nat) (K : R) := ∀ i, i < n → (x i)^2 = K*y i

theorem ordered {a b : R} (ha : 0 < a) (hb : 0 < b) (sq : a^2 ≤ b^2) : a ≤ b := by
  by_cases bad : b < a
  · have := mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
    grind
  grind

/-- The analytic product bound on any selected zeros of the first
    derivative of -S²m'. This permits boundary and repeated roots. -/
def ShiftBudget (S m : Nat → R → R) (n : Nat) (a Z B K b : R) :=
  ∀ k, k < n → ∀ y t : Nat → R, Band y k a Z → Scaled t y k K →
    Roots (fun j => weighted S m (j+1)) k b t →
      Blaschke y k Z a B

theorem shiftedPay (hc : CompleteUnit R)
    (s : Ladder S (n+1)) (d : Ladder m (n+1+1))
    (roots : Roots (Stationary m) (n+1) b u)
    (hK : 0 < K) (eq : Scaled u x (n+1) K)
    (ha : 0 < a) (hB : 1 ≤ B) (band : Band x (n+1) a Z)
    (bl : ShiftBudget S m (n+1) a Z B K b) :
    Pay x (n+1) a (121*B) := by
  obtain ⟨t,h,left⟩ := interlace (weightedZeros S roots) ((weightedDer s d).rolle hc _)
  have ex : ∀ i : Nat, ∃ z, i < n → x i ≤ z ∧ z ≤ x (i+1) ∧ z^2 = K*t i := by
    intro i
    by_cases u : i < n
    · have l := lt_of_lt_of_le ha (band i (by omega)).1
      have r := lt_of_lt_of_le ha (band (i+1) (by omega)).1
      have lo := mul_le_mul_of_nonneg_left (left i u).1 (show 0 ≤ K by grind)
      have hi := mul_le_mul_of_nonneg_left (left i u).2 (show 0 ≤ K by grind)
      rw [←eq i (by omega)] at lo
      rw [←eq (i+1) (by omega)] at hi
      obtain ⟨z,lz,rz,eq⟩ := root_interval hc l (ordered l r (le_trans lo hi)) lo hi
      exact ⟨z, fun _ => ⟨lz,rz,eq⟩⟩
    exact ⟨0,fun v => False.elim (u v)⟩
  let y := fun i => Classical.choose (ex i)
  have e : ∀ i, i < n → x i ≤ y i ∧ y i ≤ x (i+1) ∧ (y i)^2 = K*t i :=
    fun i => Classical.choose_spec (ex i)
  have a1 : Band y n a Z := by
    intro i hi
    exact ⟨le_trans (band i (by omega)).1 (e i hi).1,
      le_trans (e i hi).2.1 (band (i+1) (by omega)).2⟩
  exact low_shift (band 0 (by omega)).1 hB a1
    (bl n (by omega) y t a1 (fun i hi => (e i hi).2.2) h)
    (fun i hi => (e i hi).2.1)

theorem shifted (hc : CompleteUnit R)
    (s : Ladder S n) (d : Ladder m (n+1))
    (roots : Roots (Stationary m) n b u)
    (hK : 0 < K) (eq : Scaled u x n K)
    (ha : 1 ≤ 1024*a) (hz : a ≤ Z) (hA : 1 ≤ A) (hd : 1 ≤ D)
    (band : Band x n a Z) (je : Jensen x n Z A)
    (bl : ShiftBudget S m n a Z (A*D) K b) :
    (n:R)^2 ≤ 400000*A^2*Z*D := by
  apply middle ha hz hA hd band je
  have h := one hA hd
  cases n with
  | zero =>
    refine ⟨fun _ => 0,?_,by intro i hi; omega⟩
    rw [partialSum]; grind
  | succ n => exact shiftedPay hc s d roots hK eq (by grind) h band bl

/-- The zeroth entry of weighted is -S² m', in signed normalized units. -/
theorem weightedValue (S m : Nat → R → R) (t : R) :
    weighted S m 0 t = S 0 t ^ 2 * m 1 t := by
  simp only [weighted,convolution,partialSum,velocity,Semiring.natCast_succ]; grind

theorem weightedFirst (S m : Nat → R → R) (t : R) :
    weighted S m 1 t = S 0 t * (2*S 0 t*m 2 t + 2*S 1 t*m 1 t) := by
  simp only [weighted,convolution,partialSum,velocity,Semiring.natCast_succ,
    Semiring.natCast_zero,Nat.sub_zero,Nat.sub_self]
  grind

#print axioms shifted

end Count
