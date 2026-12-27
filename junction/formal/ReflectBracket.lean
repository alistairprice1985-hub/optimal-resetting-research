import ReflectPrimitive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


def shape (B C x:R) := x^4-B*x^2+C

def line (n:Nat) (a t:R) := a^n+t^n
def bias (n:Nat) (a t:R) := a^n*a^2+t^n*t^2

theorem exponent (q : 0≤x) (l : x≤y) (n:Nat) : x^n≤y^n := by
  by_cases h : 0<x
  · exact pow_le h l n
  have p : x=0 := by grind
  subst x
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero];exact le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    have u : 0≤y^n := by
      by_cases z : 0<y
      · exact le_of_lt (power_pos z n)
      rw [show y=(0:R) by grind]
      cases n with
      | zero => rw [Semiring.pow_zero];exact zero_le_one
      | succ j => rw [Semiring.pow_succ];grind
    have := mul_nonneg u l;grind

theorem negFirst (hc : CompleteUnit R) (u : 0≤t) (l : t<a) (n:Nat) :
    odd n 1 (a^2+t^2) (a^2*t^2) a < odd n 1 (a^2+t^2) (a^2*t^2) t := by
  have d := (smoothOdd n 1 (a^2+t^2) (a^2*t^2)).basic
  have v := ((D.const 0).sub d).strict hc u l (by
    intro x i j
    have y := lessSq u i
    have z := lessSq (le_trans u (le_of_lt i)) j
    have := mul_pos (power_pos (lt_of_le_of_lt u i) n)
      (mul_pos (show 0<x^2-t^2 by grind) (show 0<a^2-x^2 by grind))
    unfold quart;grind)
  grind

theorem chord (u : 0≤t) (i : t<x) (j : x<a) (n:Nat) :
    quart n 0 (line n a t) (bias n a t) x >
      -(a^n*t^n*(a+t))*(2*x-a-t) := by
  have z : 0<x := by grind
  have h := lessSq u i
  have y := lessSq (le_of_lt z) j
  have c := power_pos (show 0<a by grind) n
  have m := power_pos z n
  have r := exponent (le_of_lt z) (le_of_lt j) n
  by_cases v : 0<t^n
  · have l₁ := mul_le_mul_of_nonneg_right (exponent u (le_of_lt i) n)
      (le_of_lt (mul_pos c (show 0<a^2-x^2 by grind)))
    have l₂ := mul_le_mul_of_nonneg_right r (le_of_lt (mul_pos v (show 0<x^2-t^2 by grind)))
    have := mul_pos (mul_pos c v)
      (mul_pos (show 0<x-t by grind) (show 0<a-x by grind))
    unfold quart line bias;grind
  have q : t^n=0 := by
    by_cases p : 0<t
    · have := power_pos p n; grind
    have t₀ : t=0 := by grind
    subst t
    cases n with
    | zero => rw [Semiring.pow_zero] at v;grind
    | succ n => rw [Semiring.pow_succ];grind
  have := mul_pos (mul_pos c m) (show 0<a^2-x^2 by grind)
  unfold quart line bias;rw [q];grind

theorem negSecond (hc : CompleteUnit R) (u : 0≤t) (l : t<a) (n:Nat) :
    odd n 0 (line n a t) (bias n a t) t < odd n 0 (line n a t) (bias n a t) a := by
  let s := -(a^n*t^n*(a+t))
  have d := (smoothOdd n 0 (line n a t) (bias n a t)).basic
  have e₀ := (D.const s).mul ((D.id.sub (D.const a)).mul (D.id.sub (D.const t)))
  have y := (d.sub e₀).strict hc u l (by
    intro x i j
    have h := chord u i j n
    change 0<quart n 0 (line n a t) (bias n a t) x-
      (0*((x-a)*(x-t))+s*((1-0)*(x-t)+(x-a)*(1-0)))
    unfold s;grind)
  grind
#print axioms negSecond
end Reflect
