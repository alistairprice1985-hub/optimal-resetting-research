import FixedCritical
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}

theorem localChart (p : 0 ≤ r) {h : R} (l : -1 < h) :
    let b := (2+r)*(2+r+h)
    1 ≤ b ∧ (chart (r+h)-chart r)*b=h := by
  have m := mul_nonneg (show 0 ≤ 1+r by grind) (show 0 ≤ 1+r+h by grind)
  refine ⟨by grind,?_⟩
  have inv := Field.mul_inv_cancel (show 2+(r+h) ≠ 0 by grind)
  have j := Field.mul_inv_cancel (show 2+r ≠ 0 by grind)
  have := congrArg (· * (2+r)) inv
  have := congrArg (· * (2+r+h)) j
  unfold chart; grind

theorem derivativeChart (p : 0 ≤ r) (g : HasDerivative f (chart r) D) :
    HasDerivative (fun y => f (chart y)) r (D/((2+r)*(2+r))) := by
  intro ε ep
  let b := 2+r
  let d := D/(b*b)
  obtain ⟨v,vp,ve,_⟩ := smaller ep ep
  obtain ⟨s,sp,u⟩ := g v vp
  obtain ⟨k,kp,k1,k2⟩ := tiny2 (b*d) (-(b*d)) (show 0 < ε-v by grind) (show 0 < ε-v by grind)
  obtain ⟨z,zp,zs,zk⟩ := smaller sp kp
  obtain ⟨t,tp,tz,t1⟩ := smaller zp (zero_lt_one (R:=R))
  refine ⟨t,tp,?_⟩
  intro h l w ne
  let B := b*(b+h)
  let y := chart (r+h)-chart r
  obtain ⟨bp,eq⟩ := localChart (h:=h) p (by grind)
  change 1 ≤ B at bp
  change y*B=h at eq
  have h1 := mul_le_mul_of_nonneg_left bp (le_of_lt sp)
  have ll : -s < y := (mul_lt_mul_iff_of_pos_right (show 0<B by grind)).mp (by grind)
  have rr : y < s := (mul_lt_mul_iff_of_pos_right (show 0<B by grind)).mp (by grind)
  have yn : y ≠ 0 := by intro e; rw [e] at eq; grind
  have j := u y ll rr yn
  rw [show chart r+y=chart (r+h) by unfold y; grind] at j
  let U := f (chart (r+h))-f (chart r)
  have id : U/y=U/h*B := by
    have a : U/y*y=U := by rw [Field.div_eq_mul_inv]; have := Field.inv_mul_cancel yn; grind
    have a' : U/h*h=U := by rw [Field.div_eq_mul_inv]; have := Field.inv_mul_cancel ne; grind
    have := congrArg (U/h * ·) eq
    have := Minimal.cancel yn (b:=U/y-U/h*B) (by grind)
    grind
  change D-v < U/y ∧ U/y < D+v at j
  rw [id] at j
  have eqd : d*(b*b)=D := denom (mul_pos (by unfold b; grind) (by unfold b; grind))
  have err : -(ε-v) < h*(b*d) ∧ h*(b*d) < ε-v := by
    by_cases ge : 0 ≤ b*d
    · have := mul_le_mul_of_nonneg_right (show -k ≤ h by grind) ge
      have := mul_le_mul_of_nonneg_right (show h ≤ k by grind) ge
      grind
    have := mul_le_mul_of_nonpos_right (show -k ≤ h by grind) (show b*d ≤ 0 by grind)
    have := mul_le_mul_of_nonpos_right (show h ≤ k by grind) (show b*d ≤ 0 by grind)
    grind
  have := mul_le_mul_of_nonneg_left bp (le_of_lt ep)
  have q : d*B=D+h*(b*d) := by unfold B; grind
  change d-ε < U/h ∧ U/h < d+ε
  constructor <;> apply (mul_lt_mul_iff_of_pos_right (show 0<B by grind)).mp <;> grind

def RateSlope (f : R → R) (x d : R) :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ h : R, -δ < h → h < δ → h ≠ 0 → 0 ≤ x+h →
    d-ε < (f (x+h)-f x)/h ∧ (f (x+h)-f x)/h < d+ε

theorem liftChart (p : 0 ≤ r) (h : ∀ x, 0 ≤ x → g x=f (chart x))
    (j : HasDerivative f (chart r) D) : RateSlope g r (D/((2+r)*(2+r))) := by
  intro ε ep
  obtain ⟨t,tp,u⟩ := derivativeChart p j ε ep
  refine ⟨t,tp,?_⟩
  intro a l v ne q
  rw [h _ q,h _ p]
  exact u a l v ne

theorem interior (p : 0 < x) (h : RateSlope f x D) : HasDerivative f x D := by
  intro ε ep
  obtain ⟨t,tp,u⟩ := h ε ep
  obtain ⟨s,sp,q,v⟩ := smaller tp p
  exact ⟨s,sp,fun _ l r ne => u _ (by grind) (by grind) ne (by grind)⟩

#print axioms liftChart
end Fixed
