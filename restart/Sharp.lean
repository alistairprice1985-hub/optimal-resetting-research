import Std
open Std
open Lean.Grind Lean.Grind.OrderedRing
namespace Sharp
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem nonnegPow {r : R} (hr : 0 ≤ r) (n : Nat) : 0 ≤ r^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact zero_le_one
  | succ n ih => rw [Semiring.pow_succ]; exact mul_nonneg ih hr

theorem powMono {x y : R} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hx
    have h2 := mul_le_mul_of_nonneg_left h (nonnegPow (r:=y) (by grind) n)
    rw [Semiring.pow_succ, Semiring.pow_succ]
    grind

theorem powSmall {x : R} (hx : 0 ≤ x) (hy : x ≤ 1) (n : Nat) (hn : n ≥ 1) :
    x^n ≤ x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Semiring.pow_succ]
    by_cases h : n = 0
    · subst n; rw [Semiring.pow_zero]; grind
    have h1 := mul_le_mul_of_nonneg_right (ih (by omega)) hx
    have h2 := mul_le_mul_of_nonneg_left hy hx
    grind

theorem powLarge {x : R} (hx : 1 ≤ x) (n : Nat) (hn : n ≥ 1) :
    x ≤ x^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Semiring.pow_succ]
    by_cases h : n = 0
    · subst n; rw [Semiring.pow_zero]; grind
    have h1 := mul_le_mul_of_nonneg_left hx (nonnegPow (r:=x) (by grind) n)
    have h2 := ih (by omega)
    grind

variable {A M : R → R} {e t : R} {n : Nat}

/-- Algebraic data for the objective minus its value at zero. -/
structure Model (M A : R → R) (e t : R) (n : Nat) : Prop where
  order : 1 ≤ n
  eps : 0 < e
  pos : ∀ x, 0 ≤ x → 0 < A x
  eq : ∀ x, 0 ≤ x → A x * (M x - M 0) = e*x*(x^n-t*(1+x))

def Minimizes (M : R → R) (x : R) : Prop :=
  0 ≤ x ∧ ∀ y, 0 ≤ y → M x ≤ M y

theorem improves (m : Model M A e t n) (ht : 0 < t) (hs : 2*t < 1) :
    M t < M 0 := by
  have hp := powSmall (x:=t) (by grind) (by grind) n m.order
  have hsq := mul_pos ht ht
  have hm := mul_lt_mul_of_pos_left (a:=t^n-t*(1+t)) (b:=0) (by grind) (mul_pos m.eps ht)
  have he := m.eq t (by grind)
  by_cases h : M t < M 0
  · exact h
  have ha := m.pos t (by grind)
  have hb := mul_nonneg (a:=A t) (b:=M t - M 0) (by grind) (by grind)
  grind

theorem penalized (m : Model M A e t n) (hs : 2*t < 1) {x : R} (hx : 1 ≤ x) :
    M 0 < M x := by
  have hp := powLarge hx n m.order
  have h1 := mul_lt_mul_of_pos_right hs (b:=1) (c:=x) (by grind)
  have h2 := mul_pos m.eps (b:=x) (by grind)
  have h3 := mul_pos h2 (b:=x^n-t*(1+x)) (by grind)
  have he := m.eq x (by grind)
  by_cases h : M 0 < M x
  · exact h
  have ha := m.pos x (by grind)
  have hb := mul_nonpos_of_nonneg_of_nonpos (a:=A x) (b:=M x - M 0) (by grind) (by grind)
  grind

/-- The real-analysis input here is minimum attainment on [0,1]. -/
theorem globalMinimum (m : Model M A e t n) (ht : 0 < t) (hs : 2*t < 1)
    (compact : ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ ∀ y, 0 ≤ y → y ≤ 1 → M x ≤ M y) :
    ∃ x, Minimizes M x := by
  obtain ⟨x,hx,_,hmin⟩ := compact
  refine ⟨x,hx,?_⟩
  intro y hy
  cases (show y ≤ 1 ∨ 1 ≤ y from Std.le_total) with
  | inl h => exact hmin y hy h
  | inr h =>
    have h1 := hmin t (by grind) (by grind)
    have h2 := improves m ht hs
    have h3 := penalized m hs h
    grind

theorem localize (m : Model M A e t n) (ht : 0 < t) (hs : 2*t < 1)
    {x : R} (hmin : Minimizes M x) :
    0 < x ∧ x < 1 ∧ x^n < t*(1+x) := by
  obtain ⟨hx,hmin⟩ := hmin
  have h1 := hmin t (by grind)
  have h2 := improves m ht hs
  have hx1 : x < 1 := by
    by_cases h : 1 ≤ x
    · have h3 := penalized m hs h
      grind
    grind
  have hx0 : 0 < x := by grind
  refine ⟨hx0,hx1,?_⟩
  have ha := m.pos x hx
  have he := m.eq x hx
  have h3 := mul_lt_mul_of_pos_left (a:=M x - M 0) (b:=0) (by grind) ha
  by_cases h : x^n < t*(1+x)
  · exact h
  have h4 := mul_pos m.eps hx0
  have h5 := mul_nonneg (a:=e*x) (b:=x^n-t*(1+x)) (by grind) (by grind)
  grind
theorem sharpEstimate {r t K L : R} (n : Nat) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (hl : -K ≤ L) (hh : L ≤ K)
    (gap : r^n ≤ t*(1+r))
    (stationary : ((n : R)+1)*r^n - t*(1+2*r) = r*(r^n-t*(1+r))*L) :
    r^n ≤ 2*t ∧
    -((2+2*K)*r*t) ≤ ((n : R)+1)*r^n-t ∧
    ((n : R)+1)*r^n-t ≤ (2+2*K)*r*t := by
  have h1 := mul_le_mul_of_nonneg_left hu ht
  have h2 := nonnegPow hr n
  have h3 : 0 ≤ t*(1+r)-r^n := by grind
  have h4 : t*(1+r)-r^n ≤ 2*t := by grind
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hr hk)
  have h6 := mul_le_mul_of_nonneg_left hl (mul_nonneg hr h3)
  have h7 := mul_le_mul_of_nonneg_left hh (mul_nonneg hr h3)
  have h8 := mul_nonneg hr ht
  grind

/-- A denominator-free relative error estimate. For any tolerance u, choose
    d > 0 with (2+2K)d ≤ u, then restrict 2t < min(1,d^n).
    The derivative equation and uniform bound on A'/A are explicit hypotheses. -/
theorem relativeError (m : Model M A e t n) (ht : 0 < t) (hs : 2*t < 1)
    {x d K u : R} (hmin : Minimizes M x)
    (hk : 0 ≤ K) (hd : 0 ≤ d) (hu : (2+2*K)*d ≤ u) (htd : 2*t < d^n)
    (stationary : ∀ y, Minimizes M y → 0 < y → y < 1 →
      ∃ L, -K ≤ L ∧ L ≤ K ∧
      ((n : R)+1)*y^n - t*(1+2*y) = y*(y^n-t*(1+y))*L) :
    0 < x ∧ x < d ∧ - (u*t) ≤ ((n : R)+1)*x^n-t ∧
      ((n : R)+1)*x^n-t ≤ u*t := by
  obtain ⟨hx,hx1,gap⟩ := localize m ht hs hmin
  obtain ⟨L,hl,hh,he⟩ := stationary x hmin hx hx1
  obtain ⟨h2,hlow,hhigh⟩ := sharpEstimate n (r:=x) (by grind) (by grind)
    (t:=t) (by grind) hk hl hh (by grind) he
  have hxd : x < d := by
    cases (show d ≤ x ∨ x ≤ d from Std.le_total) with
    | inl h =>
      have hp := powMono hd h n
      grind
    | inr h =>
      by_cases h' : x = d
      · grind
      grind
  have hm := mul_le_mul_of_nonneg_left (a:=x) (b:=d) (c:=2+2*K) (by grind) (by grind)
  have hb := mul_le_mul_of_nonneg_right (a:=(2+2*K)*x) (b:=u) (c:=t) (by grind) (by grind)
  grind

end Sharp
#print axioms Sharp.globalMinimum
#print axioms Sharp.localize
#print axioms Sharp.relativeError

namespace Sharp
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem zeroStrict {M A : R → R} {e t x : R} {n : Nat}
    (m : Model M A e t n) (ht : t ≤ 0) (hx : 0 < x) :
    M 0 < M x := by
  have hp : 0 < x^n := by
    clear m
    induction n with
    | zero => rw [Semiring.pow_zero]; exact zero_lt_one
    | succ n ih => rw [Semiring.pow_succ]; exact mul_pos ih hx
  have h1 := mul_le_mul_of_nonneg_right ht (c:=1+x) (by grind)
  have h2 := mul_pos (mul_pos m.eps hx) (b:=x^n-t*(1+x)) (by grind)
  have h3 := m.eq x (by grind)
  have ha := m.pos x (by grind)
  by_cases h : M 0 < M x
  · exact h
  have hb := mul_nonpos_of_nonneg_of_nonpos (a:=A x) (b:=M x-M 0) (by grind) (by grind)
  grind
end Sharp
#print axioms Sharp.zeroStrict
