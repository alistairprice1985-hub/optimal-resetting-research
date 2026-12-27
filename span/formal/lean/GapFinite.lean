import GapLaguerre

/-!
A sign estimate from the three-term recurrence, uniform at and beyond 4m.
-/

noncomputable section
open Polynomial
namespace BrownianSpan

private theorem recurAux {x d : ℝ} {T : ℕ → ℝ}
    (hd : d ≤ 1)
    (hT : ∀ n : ℕ, T (n+2) = (x-(2*(n:ℝ)+3+d)) * T (n+1)
        - ((n:ℝ)+1)*((n:ℝ)+1+d) * T n)
    {n : ℕ} (hp : 0 < T n) (hq : ((n:ℝ)+2) * T n < T (n+1)) :
    (x-(3*(n:ℝ)+5)) * T (n+1) < T (n+2) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hq' : ((n:ℝ)+1+d) * T n < T (n+1) :=
    (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)+1+d ≤ (n:ℝ)+2) hp.le).trans_lt hq
  have hq0 : 0 < T (n+1) := lt_trans (by positivity) hq
  rw [hT]
  linarith only [mul_lt_mul_of_pos_left hq' (show 0 < (n:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hd hq0.le]

private theorem recurSmall {x d : ℝ} {T : ℕ → ℝ}
    (hd : d ≤ 1) (h0 : T 0 = 1) (h1 : T 1 = x-1-d)
    (hT : ∀ n : ℕ, T (n+2) = (x-(2*(n:ℝ)+3+d)) * T (n+1)
        - ((n:ℝ)+1)*((n:ℝ)+1+d) * T n)
    {m : ℕ} (hm : 2 ≤ m) (hx : 4*(m:ℝ) ≤ x) {n : ℕ} (hn : n < m) :
    0 < T n ∧ ((n:ℝ)+2) * T n < T (n+1) := by
  induction n with
  | zero =>
    have mm : (2:ℝ) ≤ m := by exact_mod_cast hm
    rw [h0, h1, Nat.cast_zero]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih (Nat.lt_of_succ_lt hn)
    have hq0 : 0 < T (n+1) := lt_trans (by positivity) hq
    refine ⟨hq0, lt_of_le_of_lt ?_ (recurAux hd hT hp hq)⟩
    have nl : (n:ℝ)+2 ≤ m := by exact_mod_cast (show n + 2 ≤ m from hn)
    apply mul_le_mul_of_nonneg_right _ hq0.le
    rw [Nat.cast_succ]
    linarith

private theorem recurLarge {x d : ℝ} {T : ℕ → ℝ}
    (hd : d ≤ 1) (h0 : T 0 = 1) (h1 : T 1 = x-1-d)
    (hT : ∀ n : ℕ, T (n+2) = (x-(2*(n:ℝ)+3+d)) * T (n+1)
        - ((n:ℝ)+1)*((n:ℝ)+1+d) * T n)
    {m : ℕ} (hm : 2 ≤ m) (hx : 4*(m:ℝ) ≤ x) :
    0 < T m ∧ 0 < T (m+1) := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨hp,hq⟩ := recurSmall hd h0 h1 hT hm hx (Nat.lt_succ_self n)
    have hq0 : 0 < T (n+1) := lt_trans (by positivity) hq
    refine ⟨hq0, lt_of_le_of_lt ?_ (recurAux hd hT hp hq)⟩
    have nl : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Nat.cast_succ] at hx
    exact mul_nonneg (by linarith) hq0.le

private theorem lagSign {m : ℕ} {x : ℝ} (hm : 2 ≤ m) (hx : 4*(m:ℝ) ≤ x) :
    0 < (-1:ℝ)^m * eval x (lag m) ∧
      0 < (-1:ℝ)^(m+1) * eval x (lag (m+1)) := by
  apply recurLarge (d:=0) (T:=fun i => (-1:ℝ)^i * eval x (lag i)) (by norm_num)
    _ _ _ hm hx
  · simp [lag]
  · simp [lag]
  · intro n
    dsimp only
    rw [lagTwo]
    simp only [eval_sub, eval_mul, eval_add, eval_natCast, eval_X, eval_one, eval_ofNat,
      eval_pow, pow_succ]
    ring

private theorem lagOneSign {m : ℕ} {x : ℝ} (hm : 2 ≤ m) (hx : 4*(m:ℝ) ≤ x) :
    0 < (-1:ℝ)^m * eval x (lagOne m) ∧
      0 < (-1:ℝ)^(m+1) * eval x (lagOne (m+1)) := by
  apply recurLarge (d:=1) (T:=fun i => (-1:ℝ)^i * eval x (lagOne i)) le_rfl
    _ _ _ hm hx
  · simp [lagOne, lag]
  · simp [lagOne, lag]
    ring
  · intro n
    dsimp only
    rw [lagOneTwo]
    simp only [eval_sub, eval_mul, eval_add, eval_natCast, eval_X, eval_one, eval_ofNat,
      pow_succ]
    ring

theorem lagBound {m : ℕ} {v : ℝ} (hm : 2 ≤ m) (hv : eval v (lag (m+1)) = 0) :
    v < 4*(m:ℝ) := by
  by_contra! h
  have p := (lagSign hm h).2
  simp [hv] at p

theorem lagOneBound {m : ℕ} {u : ℝ} (hm : 2 ≤ m) (hu : eval u (lagOne (m+1)) = 0) :
    u < 4*(m:ℝ) := by
  by_contra! h
  have p := (lagOneSign hm h).2
  simp [hu] at p

theorem lagOneBoundPrev {m : ℕ} {b : ℝ} (hm : 2 ≤ m) (hb : eval b (lagOne m) = 0) :
    b < 4*(m:ℝ) := by
  by_contra! h
  have p := (lagOneSign hm h).1
  simp [hb] at p

#print axioms lagBound
#print axioms lagOneBound
#print axioms lagOneBoundPrev
end BrownianSpan
