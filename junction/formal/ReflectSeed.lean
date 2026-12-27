import ReflectBracket
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


structure Seed (n : Nat) (t a B C : R) : Prop where
  low : 0≤t
  size : t≤a
  ap : 0<a
  cp : 0<C
  same : odd n 1 B C a=odd n 1 B C t
  anti : quart n 1 B C a+quart n 1 B C t=0
  head : ∀ x, 0≤x → x≤t → 0≤quart n 1 B C x
  endSign : shape B C a≤0
  tied : t=a → ∀ x, a<x → 0<quart n 1 B C x

theorem powNN (u : 0≤x) (n:Nat) : 0≤x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero];exact zero_le_one
  | succ n ih => rw [Semiring.pow_succ];exact mul_nonneg ih u

theorem balance (hc : CompleteUnit R) (u : 0≤t) (v : t≤a) (n:Nat) :
    ∃ w, 0≤w ∧ (t=a → w=0) ∧ (t<a → 0<w) ∧
    odd n 1 (a^2+t^2) (a^2*t^2) t - odd n 1 (a^2+t^2) (a^2*t^2) a =
      w*(odd n 0 (line n a t) (bias n a t) a-odd n 0 (line n a t) (bias n a t) t) := by
  by_cases y : t=a
  · subst t;exact ⟨0,le_refl _,by grind,by grind,by grind⟩
  have z : t<a := by grind
  have f := negFirst hc u z n
  have g := negSecond hc u z n
  generalize ha : odd n 1 (a^2+t^2) (a^2*t^2) t - odd n 1 (a^2+t^2) (a^2*t^2) a = A
  generalize hb : odd n 0 (line n a t) (bias n a t) a-odd n 0 (line n a t) (bias n a t) t = B
  have ap : 0<A := by grind
  have bp : 0<B := by grind
  have p := mul_pos (inv_pos_iff.mpr bp) ap
  refine ⟨_,le_of_lt p,by grind,fun _ => p,?_⟩
  rw [show B⁻¹*A*B=(B⁻¹*B)*A by grind,Field.inv_mul_cancel (by grind),Semiring.one_mul]

theorem seed (hc : CompleteUnit R) (u : 0≤t) (v : t≤a) (p : 0<a) (n:Nat) :
    ∃ B C, Seed n t a B C := by
  obtain ⟨w,m,j,k,i⟩ := balance hc u v n
  let B := a^2+t^2+w*line n a t
  let C := a^2*t^2+w*bias n a t
  have cp : 0<C := by
    have q := mul_pos (power_pos p n) (sq p)
    have := mul_nonneg (powNN u n) (sq_nonneg (a:=t))
    have h : 0<bias n a t := by unfold bias;grind
    have := mul_nonneg (sq_nonneg (a:=a)) (sq_nonneg (a:=t))
    unfold C
    by_cases y : t=a
    · rw [y,j y];have := mul_pos (sq p) (sq p);grind
    have := mul_pos (k (by grind)) h; grind
  refine ⟨B,C,u,v,p,cp,?_,?_,?_,?_,?_⟩
  · unfold odd at i
    unfold odd B C;grind
  · unfold quart B C line bias;grind
  · intro x x₀ x₁
    have y := leSq x₀ x₁
    have z := leSq x₀ (le_trans x₁ v)
    have := mul_nonneg (show 0≤a^2-x^2 by grind) (show 0≤t^2-x^2 by grind)
    have := mul_nonneg (mul_nonneg m (powNN u n)) (show 0≤t^2-x^2 by grind)
    have := mul_nonneg (mul_nonneg m (power_pos p n |> le_of_lt)) (show 0≤a^2-x^2 by grind)
    unfold quart B C line bias
    exact mul_nonneg (powNN x₀ n) (by grind)
  · have := mul_nonneg (mul_nonneg m (powNN u n)) (show 0≤a^2-t^2 by have := leSq u v;grind)
    unfold shape B C line bias;grind
  intro h x l
  have := sq (show 0<x^2-a^2 by have := lessSq (le_of_lt p) l;grind)
  unfold quart B C
  rw [j h,h]
  exact mul_pos (power_pos (lt_trans p l) n) (by grind)
#print axioms seed
end Reflect
