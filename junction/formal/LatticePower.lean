import Lattice
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

theorem powerLip (a : mag u≤x) (b : mag v≤x) (l : mag (u-v)≤δ) (n : Nat) :
    mag (pow u (n+1)-pow v (n+1))≤((n+1:Nat):R)*x^n*δ := by
  have g := le_trans (magNN _) a
  induction n with
  | zero =>
    simp only [pow,Semiring.pow_zero,
      show real 1*u-real 1*v=u-v by apply Bridge.ext <;> simp <;> grind]
    grind
  | succ n ih =>
    have y := cprod (show mag (pow u (n+1))≤x^(n+1) by
      rw [magPow];exact powWeak (magNN _) a _) l
    have z := cnorm y (cprod ih b)
    rw [pow,show pow v (n+2)=pow v (n+1)*v from rfl,
      show ∀ A B:C R,A*u-B*v=A*(u-v)+(A-B)*v by intros;apply Bridge.ext <;> simp <;> grind]
    rw [Semiring.natCast_succ]
    rw [Semiring.pow_succ] at z ⊢
    exact le_trans z (by grind)

theorem geometricFactor (v : 0≤x) (_q : x<1) (n : Nat) :
    ((n+1:Nat):R)*(1-x)*x^n≤1 := by
  have a (k : Nat) : (1+(k:R)*(1-x))*x^k≤1 := by
    induction k with
    | zero => rw [Semiring.natCast_zero,Semiring.pow_zero];grind
    | succ k ih =>
      have := mul_nonneg (mul_nonneg (show 0≤(k:R)+1 by have := cast_nn (R:=R) k;grind)
        (sq_nonneg (a:=1-x))) (High.pow_nn v k)
      rw [Semiring.natCast_succ,Semiring.pow_succ]
      grind
  have := a n
  have := mul_nonneg v (High.pow_nn v n)
  rw [Semiring.natCast_succ];grind

theorem monomial (a : mag u≤x) (b : mag v≤x) (q : x<1)
    (l : mag (u-v)≤δ) (h : 2*m≤N) :
    (1-x)*mag (pow u (N+1)-pow v (N+1))≤2*x^m*δ := by
  have c := le_trans (magNN _) a
  have d := le_trans (magNN _) l
  obtain ⟨k,e⟩ : ∃ k,N=k+m := ⟨N-m,by omega⟩
  have g : ((N+1:Nat):R)≤2*((k+1:Nat):R) := by
    have := natCast_le_natCast_of_le (R:=R) (N+1) (2*(k+1)) (by omega)
    rw [Semiring.natCast_mul,show ((2:Nat):R)=2 by grind] at this;exact this
  have j := mul_le_mul_of_nonneg_left (powerLip a b l N) (show 0≤1-x by grind)
  have t : x^N=x^k*x^m := by rw [e,Semiring.pow_add]
  rw [t] at j
  have := mul_le_mul_of_nonneg_right g (mul_nonneg (show 0≤1-x by grind)
    (mul_nonneg (High.pow_nn c k) (mul_nonneg (High.pow_nn c m) d)))
  have := mul_le_mul_of_nonneg_right (geometricFactor c q k) (mul_nonneg (High.pow_nn c m) d)
  grind

#print axioms monomial

end Optical.Lattice
