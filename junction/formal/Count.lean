import MomentsLow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

theorem sum_mono (h : ∀ i, i < n → x i ≤ y i) :
    partialSum x n ≤ partialSum y n := by
  induction n with
  | zero => rw [partialSum,partialSum]; exact le_refl _
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [partialSum,partialSum]
    grind

theorem sum_scale (x : Nat → R) (n : Nat) (b : R) :
    partialSum (fun i => b*x i) n = b*partialSum x n := by
  induction n with
  | zero => simp only [partialSum]; grind
  | succ n h => rw [partialSum,partialSum,h]; grind

theorem sum_head (x : Nat → R) (n : Nat) :
    partialSum x (n+1) = x 0 + partialSum (fun i => x (i+1)) n := by
  induction n with
  | zero => simp only [partialSum]; grind
  | succ n h =>
    rw [partialSum,h,show partialSum (fun i => x (i+1)) (n+1) =
      partialSum (fun i => x (i+1)) n + x (n+1) from rfl]
    grind

theorem sum_nn (h : ∀ i, i < n → 0 ≤ x i) : 0 ≤ partialSum x n := by
  induction n with
  | zero => rw [partialSum]; exact le_refl _
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [partialSum]; grind

theorem product {x y A B : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xa : x ≤ A) (yb : y ≤ B) : x*y ≤ A*B :=
  le_trans (mul_le_mul_of_nonneg_right xa hy)
    (mul_le_mul_of_nonneg_left yb (le_trans hx xa))

theorem fourth {x y : R} (hx : 0 ≤ x) (e : x ≤ y) : x^4 ≤ y^4 := by
  have s := product hx hx e e
  have := product (mul_nonneg hx hx) (mul_nonneg hx hx) s s
  grind

theorem amgm {x y a b t : R} (hx : 0 < x) (ha : 0 ≤ a)
    (h : a ≤ x*y) : 2*a*b*t ≤ b^2*x + a*t^2*y := by
  have sq := sq_nonneg (a:=b*x-a*t)
  have ht := mul_nonneg ha (sq_nonneg (a:=t))
  have := mul_le_mul_of_nonneg_left h ht
  apply (mul_le_mul_iff_of_pos_left hx).mp
  grind

/-- Weighted count for two complementary budgets, allowing repeated points. -/
theorem weights (ha : 0 ≤ a) (hb : 0 < B)
    (h : ∀ i, i < n → 0 < x i ∧ a ≤ x i * y i)
    (hx : partialSum x n ≤ A) (hy : partialSum y n ≤ B) :
    a*(n:R)^2 ≤ A*B := by
  have aux : ∀ k : Nat, k ≤ n →
      (k:R)*(2*a*B*(n:R)) ≤ B^2*partialSum x k + a*(n:R)^2*partialSum y k := by
    intro k
    induction k with
    | zero => intro; simp only [partialSum,Semiring.natCast_zero]; grind
    | succ k ih =>
      intro hk
      have p := ih (by omega)
      have q := amgm (b:=B) (t:=(n:R)) (h k hk).1 ha (h k hk).2
      rw [partialSum,partialSum,Semiring.natCast_succ]
      grind
  have v := aux n (by omega)
  have j := mul_le_mul_of_nonneg_left hx (sq_nonneg (a:=B))
  have l := mul_le_mul_of_nonneg_left hy (mul_nonneg ha (sq_nonneg (a:=(n:R))))
  apply (mul_le_mul_iff_of_pos_left hb).mp
  grind

def prod (f : Nat → R) : Nat → R
  | 0 => 1
  | j+1 => prod f j * f j

theorem prod_nn (h : ∀ i, i < n → 0 ≤ x i) : 0 ≤ prod x n := by
  induction n with
  | zero => rw [prod]; exact zero_le_one
  | succ n ih => exact mul_nonneg (ih (fun i hi => h i (by omega))) (h n (by omega))

def losses (x : Nat → R) := fun i => 1-x i

/-- Greedy grouping into blocks of total loss at least one.
    Each such block costs a factor of two. -/
theorem pack (h : ∀ i, i < n → 0 ≤ x i ∧ x i ≤ 1) :
    ∃ k : Nat, ∃ r : R, 0 ≤ r ∧ r < 1 ∧
      partialSum (losses x) n ≤ 2*(k:R)+r ∧
      prod x n * 2^k * (1+r) ≤ 1 := by
  induction n with
  | zero =>
    refine ⟨0,0,by grind,zero_lt_one,?_⟩
    simp only [prod,partialSum,Semiring.natCast_zero,Semiring.pow_zero]
    grind
  | succ n ih =>
    obtain ⟨k,r,hr,hu,sum,pr⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨l,t⟩ := h n (by omega)
    have pn := prod_nn (n:=n) (x:=x) (fun i hi => (h i (by omega)).1)
    have pk := power_pos (show (0:R) < 2 by grind) k
    have a := mul_nonneg (show 0 ≤ 1-x n by grind) (show 0 ≤ r+(1-x n) by grind)
    have b := mul_le_mul_of_nonneg_left (show x n*(1+(r+(1-x n))) ≤ 1+r by grind)
      (mul_nonneg pn (show (0:R) ≤ 2^k by grind))
    have z : prod x (n+1)*2^k*(1+(r+(1-x n))) ≤ 1 := by rw [prod]; grind
    have eq : partialSum (losses x) (n+1) = partialSum (losses x) n + (1-x n) := rfl
    by_cases e : r+(1-x n) < 1
    · exact ⟨k,r+(1-x n),by grind,e,by grind,z⟩
    have nn := mul_nonneg (prod_nn (n:=n+1) (x:=x) (fun i hi => (h i hi).1))
      (show (0:R) ≤ 2^k by grind)
    have w := mul_le_mul_of_nonneg_left (show 2 ≤ 1+(r+(1-x n)) by grind) nn
    refine ⟨k+1,0,by grind,zero_lt_one,?_,?_⟩
    · rw [Semiring.natCast_succ]; grind
    · rw [Semiring.pow_succ]; grind

/-- Converts a multiplicative Jensen or Blaschke estimate to additive weights
    without assuming logarithms in the ordered field. -/
theorem cost (h : ∀ i, i < n → 0 ≤ x i ∧ x i ≤ 1)
    (budget : 1 ≤ prod x n * 2^p) :
    partialSum (losses x) n ≤ 2*(p:R)+1 := by
  obtain ⟨j,r,hr,hu,v,e⟩ := pack h
  have pk := power_pos (show (0:R) < 2 by grind) j
  have pn := prod_nn (n:=n) (x:=x) (fun i hi => (h i hi).1)
  have positive : 0 < prod x n := by
    by_cases z : prod x n = 0
    · rw [z] at budget; grind
    grind
  have := mul_nonneg (mul_nonneg pn (show (0:R) ≤ 2^j by grind)) hr
  have w : (2:R)^j ≤ 2^p :=
    (mul_le_mul_iff_of_pos_left positive).mp (by grind)
  have cmp := pow_reflect (show (1:R) < 2 by grind) w
  have q := cast_nn (R:=R) (p-j)
  have u : (j:R) + ((p-j:Nat):R) = (p:R) := by
    rw [←Semiring.natCast_add,show j+(p-j)=p by omega]
  grind

end Count
