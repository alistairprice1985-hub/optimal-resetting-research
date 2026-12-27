import HighPoly
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Count
variable {p μ u : Nat → R} {d : R}

/-- p i = |μ_i + z|/(μ_i+d) with d=τ². Upper and lower estimates
    only use the real scalar consequences of complex geometry. -/
def Normalized (μ u p : Nat → R) (d : R) :=
  ∀ i, 0 ≤ u i ∧ u i = p i*(μ i+d)

theorem upperFactor (m : 0 < a) (hd : 0 < d) (norm : 0 ≤ b ∧ b = c*(a+d))
    (h : b ≤ a+90*d) : 0 ≤ c ∧ c ≤ 90 := by
  constructor <;> apply (mul_le_mul_iff_of_pos_right (show 0 < a+d by grind)).mp <;> grind

theorem lowerFactor (m : 0 < a) (hd : 0 < d) (norm : 0 ≤ b ∧ b = c*(a+d))
    (h : a ≤ b) (q : d ≤ 4*b) : 1 ≤ 5*c :=
  (mul_le_mul_iff_of_pos_right (show 0 < a+d by grind)).mp (by grind)

theorem lowerQ (m : ∀ i, 0 < μ i) (hd : 0 < d) (norm : Normalized μ u p d)
    (h : ∀ i, μ i ≤ u i ∧ d ≤ 4*u i) (n : Nat) : 1 ≤ 5^n*prod p n := by
  induction n with
  | zero => rw [prod,Semiring.pow_zero]; grind
  | succ n ih =>
    have := Count.product zero_le_one zero_le_one ih (lowerFactor (m n) hd (norm n) (h n).1 (h n).2)
    rw [prod,Semiring.pow_succ]; grind

def Omit (p : Nat → R) (i : Nat) := fun j => if i=j then 1 else p j

theorem upperQ (h : ∀ i, 0 ≤ p i ∧ p i ≤ 90) (n : Nat) :
    0 ≤ prod p n ∧ prod p n ≤ 90^n := by
  induction n with
  | zero => rw [prod,Semiring.pow_zero]; grind
  | succ n ih =>
    rw [prod,Semiring.pow_succ]
    exact ⟨mul_nonneg ih.1 (h n).1,Count.product ih.1 (h n).1 ih.2 (h n).2⟩

theorem omitQ (h : ∀ i, 0 ≤ p i ∧ p i ≤ 90) (i n : Nat) :
    0 ≤ prod (Omit p i) n ∧ prod (Omit p i) n ≤ 90^n := by
  apply upperQ
  intro j
  unfold Omit
  split
  · grind
  exact h j

theorem cancelFactor (p : Nat → R) (i n : Nat) (e : i < n) :
    p i * prod (Omit p i) n = prod p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prod,prod]
    by_cases j : i=n
    · subst i
      have u : prod (Omit p n) n = prod p n := by
        have l : ∀ k, k ≤ n → prod (Omit p n) k = prod p k := by
          intro k
          induction k with
          | zero => intro; rfl
          | succ k hk =>
            intro g
            rw [prod,prod,hk (by omega),show Omit p n k = p k from if_neg (by omega)]
        exact l n (by omega)
      rw [u,show Omit p n n = 1 from if_pos rfl]
      grind
    rw [show Omit p i n = p n from if_neg j]
    have := ih (by omega)
    grind

/-- The canceled denominator is μ+d on low modes, |μ+z| on
    omitted modes. This argument allows z exactly at a low pole. -/
theorem radialBound (m : 0 < a) (hd : 0 < d) (l : d ≤ r)
    (cnd : b = a+d ∨ (100*d < a ∧ a-90*d ≤ b)) :
    0 < b ∧ d*(a+r) ≤ 20*r*b := by
  have p := mul_le_mul_of_nonneg_left l (show 0 ≤ a by grind)
  rcases cnd with e|⟨x,y⟩
  · rw [e]
    have := mul_pos (show 0 < r by grind) hd
    have := mul_pos (show 0 < r by grind) m
    grind
  have t := mul_le_mul_of_nonneg_left (show a ≤ 10*b by grind) (show 0 ≤ r by grind)
  have := mul_le_mul_of_nonneg_right (show d ≤ a by grind) (show 0 ≤ r by grind)
  grind

#print axioms lowerQ
#print axioms cancelFactor

end High
