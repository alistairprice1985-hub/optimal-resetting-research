import HighCoef
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Count
variable {v w : Nat → R} {f : Nat → R → R}

def Expansion (g : R → Nat → Nat → R) (f : Nat → R → R) :=
  ∀ t, 0 ≤ t → ∀ j, (∀ n, g t n j ≤ f j t) ∧
    (∀ c, (∀ n, g t n j ≤ c) → f j t ≤ c)

def Mass (v : Nat → R) (r : R) := ∀ n, Moments.partialSum (terms v r) n ≤ 4

def Family (v : Nat → R) (f : Nat → R → R) :=
  Expansion (coef v) f ∨ Expansion (diffCoef v) f

theorem growth (h : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (m : Major v w t s) (maxi : ∀ n, prod w n ≤ A) (e : Family v f) (j : Nat) :
    f j t ≤ A*f j s := by
  rcases e with e|e
  · apply (e t ht j).2
    intro n
    exact le_trans (compare h ht hs m n j)
      (Count.product (prod_nn (fun i _ => by have := m.one i; grind))
        (coef_nn h hs n j) (maxi n) ((e s hs j).1 n))
  apply (e t ht j).2
  intro n
  exact le_trans (compareDiff h ht hs m n j)
    (Count.product (prod_nn (fun i _ => by have := m.one i; grind))
      (diff_nn h hs n j) (maxi n) ((e s hs j).1 n))

theorem polynomial (h : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (tr : t ≤ 4*r) (d : Mass v r) (e : Family v f) (j : Nat) :
    f j t ≤ 2^64*(1+t)^8*f j s := by
  have nn : ∀ i, 0 ≤ v i := fun i => (h i).1
  apply growth nn ht hs (w:=factor v t) _ (fun n => partialPolynomial h hr ht tr (d n)) e
  refine ⟨factor_one nn ht,?_⟩
  intro i
  have p := factor_one nn ht i
  have := mul_le_mul_of_nonneg_left (factor_one nn hs i) (show 0 ≤ factor v t i by grind)
  grind

theorem fixed (h : ∀ i, 0 ≤ v i) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (tr : t ≤ 9*r) (d : Mass v r) (e : Family v f) (j : Nat) :
    f j t ≤ 2^64*f j r := by
  let u := fun i => intermediate (terms v r i)
  have gn : ∀ i, 0 ≤ terms v r i := fun i => (unit hr (h i)).1
  have m : Major v (fun i => (u i)^64) t r := by
    constructor
    · intro i
      have b : 1+8*terms v r i ≤ (u i)^64 := boost (gn i)
      have := gn i; grind
    intro i
    have c : terms v r i * (1+r*v i) = r*v i := clearContrib hr (h i)
    have a := mul_nonneg hr (h i)
    have p := mul_le_mul_of_nonneg_right tr (h i)
    have b := mul_le_mul_of_nonneg_right (boost (gn i)) (show 0 ≤ 1+r*v i by grind)
    unfold u factor
    have eq : (1+8*terms v r i)*(1+r*v i) = 1+9*r*v i := by grind
    rw [eq] at b; grind
  apply growth h ht hr m _ e
  intro n
  have p : 0 < prod u n := by
    induction n with
    | zero => exact zero_lt_one
    | succ n ih =>
      rw [prod]; exact mul_pos ih (by have := intermediate_ge (gn n); unfold u; grind)
  have q : prod u n ≤ 2 := scaledProduct gn (d n)
  have eq : prod (fun i => (u i)^64) n = (prod u n)^64 := by
    clear p q
    induction n with
    | zero => simp only [prod]; grind
    | succ n ih => rw [prod,prod,ih,Moments.pow_mul_base]
  rw [eq]
  exact Moments.pow_le p q 64

#print axioms polynomial
#print axioms fixed

end High
