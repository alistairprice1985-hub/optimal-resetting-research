import HighSpectrum
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

open Count
variable {v : Nat → R}

def factor (v : Nat → R) (t : R) := fun i => 1+t*v i
def terms (v : Nat → R) (r : R) := fun i => contribution r (v i)
def intermediate (x : R) := 1+x*(8:R)⁻¹

theorem intermediate_eq (x : R) : 8*intermediate x = 8+x := by
  have := Field.inv_mul_cancel (a:=(8:R)) (by grind)
  unfold intermediate; grind

theorem intermediate_ge (h : 0 ≤ s) : 1 ≤ intermediate s := by
  have := intermediate_eq s; grind

theorem bernoulli (h : 0 ≤ s) (n : Nat) :
    1+(n:R)*(s*(8:R)⁻¹) ≤ (intermediate s)^n := by
  induction n with
  | zero => rw [Semiring.natCast_zero,Semiring.pow_zero]; grind
  | succ n ih =>
    have i := intermediate_ge h
    have j := mul_le_mul_of_nonneg_right ih (show 0 ≤ intermediate s by grind)
    have := mul_nonneg (Moments.cast_nn (R:=R) n) (sq_nonneg (a:=s*(8:R)⁻¹))
    rw [Semiring.pow_succ,Semiring.natCast_succ]
    unfold intermediate at *
    grind

theorem boost (h : 0 ≤ s) : 1+8*s ≤ (intermediate s)^64 := by
  have t := bernoulli h 64
  rw [show ((64:Nat):R) = 64 from Semiring.natCast_eq_ofNat 64] at t
  have e : 64*(s*(8:R)⁻¹) = 8*s := by
    have := Field.inv_mul_cancel (a:=(8:R)) (by grind)
    grind
  rw [e] at t
  exact t

theorem scaledProduct {u : Nat → R} (h : ∀ i, 0 ≤ u i)
    (d : Moments.partialSum u n ≤ 4) :
    prod (fun i => intermediate (u i)) n ≤ 2 := by
  let f := fun i => intermediate (u i)
  have a : ∀ k, 0 ≤ prod f k :=
    fun k => prod_nn (fun i _ => by have := intermediate_ge (h i); unfold f; grind)
  have b : ∀ k, prod f k*(8-Moments.partialSum u k) ≤ 8 := by
    intro k
    induction k with
    | zero => rw [prod,Moments.partialSum]; grind
    | succ k ih =>
      have v := h k
      have p := sum_nn (x:=u) (n:=k) (fun i _ => h i)
      have q := intermediate_ge v
      have e : 8*f k = 8+u k := intermediate_eq _
      have z := mul_le_mul_of_nonneg_right (show 1 ≤ f k from q)
        (show 0 ≤ Moments.partialSum u k + u k by grind)
      have m := mul_le_mul_of_nonneg_left
        (show f k*(8-(Moments.partialSum u k+u k)) ≤ 8-Moments.partialSum u k by grind) (a k)
      rw [prod,Moments.partialSum]
      grind
  have t := b n
  have l := mul_le_mul_of_nonneg_left d (a n)
  change prod f n ≤ 2
  grind

theorem nonnegFactors (h : ∀ i, 0 ≤ v i) (ht : 0 ≤ t) (k : Nat) :
    0 ≤ prod (factor v t) k :=
  prod_nn (fun i _ => by have := mul_nonneg ht (h i); unfold factor; grind)

theorem partialGrowth (h : ∀ i, 0 ≤ v i) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (tr : t ≤ 9*r) (d : Moments.partialSum (terms v r) n ≤ 4) :
    prod (factor v t) n ≤ 2^64*prod (factor v r) n := by
  let f := fun i => intermediate (terms v r i)
  have gn : ∀ i, 0 ≤ terms v r i := fun i => (unit hr (h i)).1
  have pn : ∀ k, 0 ≤ prod f k := fun k => prod_nn
    (fun i _ => by have := intermediate_ge (gn i); unfold f; grind)
  have growth : ∀ k, prod (factor v t) k ≤ (prod f k)^64*prod (factor v r) k := by
    intro k
    induction k with
    | zero => simp only [prod]; grind
    | succ k ih =>
      have c : terms v r k * (1+r*v k) = r*v k := clearContrib hr (h k)
      have a := mul_nonneg hr (h k)
      have p := mul_le_mul_of_nonneg_right tr (h k)
      have b := mul_le_mul_of_nonneg_right (boost (gn k)) (show 0 ≤ 1+r*v k by grind)
      have g : factor v t k ≤ (f k)^64*factor v r k := by
        unfold f factor
        have eq : (1+8*terms v r k)*(1+r*v k) = 1+9*r*v k := by grind
        rw [eq] at b; grind
      have l := Count.product (nonnegFactors h ht k)
        (show 0 ≤ factor v t k by have := mul_nonneg ht (h k); unfold factor; grind) ih g
      simp only [prod,Moments.pow_mul_base]
      grind
  have q : prod f n ≤ 2 := scaledProduct gn d
  have p : (prod f n)^64 ≤ 2^64 := by
    have z := pn n
    by_cases l : 0 < prod f n
    · exact Moments.pow_le l q 64
    have eq : prod f n = 0 := by grind
    rw [eq]
    grind
  exact le_trans (growth n) (mul_le_mul_of_nonneg_right p (nonnegFactors h hr n))

#print axioms partialGrowth

end High
