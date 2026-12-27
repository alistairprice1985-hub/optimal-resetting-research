import LatticeCost
import DiskPower
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem valDiff (x : Nat → R) (q : mag z≤1) (N m : Nat) :
    mag (valP x (m+N) z-valP x m z) ≤ (mag z)^m*cost x (m+N) := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add,valP,show ∀ u:C R,u-real 0=u by intros;apply Bridge.ext <;> simp <;> grind,
      Semiring.pow_zero,Semiring.one_mul]
    exact size _ _ q
  | succ m ih =>
    have i := cprod (le_refl (mag z)) (ih (drop x))
    have := mul_nonneg (High.pow_nn (magNN z) (m+1)) (normNN (x 0))
    rw [Nat.succ_add,valP,valP,show ∀ a b c d:C R,a+b*c-(a+b*d)=b*(c-d) by
      intros;apply Bridge.ext <;> simp <;> grind,cost,Semiring.pow_succ]
    rw [Semiring.pow_succ] at this
    grind

/-- Elementary geometric decay sufficient to pass from the residual
    of an individual filter to a uniform error bound. -/
theorem vanishPow (hc : CompleteUnit R) (p : 0≤x) (q : x<1) (y : 0<B) (u : 0<t) (m : Nat) :
    ∃ N, B*x^(m+N) < t := by
  have g : 0<1-x := by grind
  have a (n : Nat) : (1+(n:R)*(1-x))*x^n≤1 := by
    induction n with
    | zero => rw [Semiring.natCast_zero,Semiring.pow_zero];grind
    | succ n ih =>
      have := mul_nonneg (mul_nonneg (show 0≤(n:R)+1 by have := cast_nn (R:=R) n;grind)
        (sq_nonneg (a:=1-x))) (High.pow_nn p n)
      rw [Semiring.natCast_succ,Semiring.pow_succ]
      grind
  obtain ⟨k,v,_⟩ := stepCount hc (mul_pos g u) y
  refine ⟨k,?_⟩
  have i := mul_nonneg (mul_nonneg (cast_nn m) (le_of_lt g)) (le_of_lt u)
  have l : B<(1+((m+k:Nat):R)*(1-x))*t := by rw [Semiring.natCast_add];grind
  have j := mul_le_mul_of_nonneg_right (a (m+k)) (le_of_lt u)
  by_cases b : x^(m+k)=0
  · rw [b,Semiring.mul_zero];exact u
  have := mul_lt_mul_of_pos_right l (show 0<x^(m+k) by have := High.pow_nn p (m+k);grind)
  grind

theorem tighten (hc : CompleteUnit R) (q : mag z<1)
    (j : ∀ N,cost p N≤B) (l : 0<t)
    (u : ∀ N,mag (U-valP p (N+1) z)≤t*(mag z)^N) (m : Nat) :
    mag (U-valP p m z)≤B*(mag z)^m := by
  by_cases e : B*(mag z)^m<mag (U-valP p m z)
  · obtain ⟨k,a⟩ := vanishPow hc (magNN z) q l
      (show 0<mag (U-valP p m z)-B*(mag z)^m by grind) m
    have w := valDiff p (le_of_lt q) (k+1) m
    have d := mul_le_mul_of_nonneg_left (j (m+(k+1))) (High.pow_nn (magNN z) m)
    have i := cnorm (u (m+k)) (le_trans w d)
    rw [show U-valP p (m+k+1) z+(valP p (m+(k+1)) z-valP p m z)=U-valP p m z by
      rw [Nat.add_assoc]; apply Bridge.ext <;> simp <;> grind] at i
    grind
  grind

#print axioms tighten

end Optical.Lattice
