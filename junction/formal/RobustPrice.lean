import RobustScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}


def bill (r P S V W ρ σ : R) := P+S*ρ+(V+W*(r*ρ))*σ

structure Bounds (b c r P S V W : R) : Prop where
  left : 0<b
  middle : b≤c
  unit : b+c=1
  rate : 0≤r
  origin : 0≤P
  path : 1≤S
  bend : c≤V
  cross : b*c≤W
  low : 0<r → 4*r≤1 → P≤2 ∧ S≤2 ∧ V≤2 ∧ W≤2*b*c

namespace Bounds
variable (j₀ : Bounds b c r P S V W)
include j₀

theorem lower (p : 0≤ρ) (g₀ : 0≤σ) :
    ρ+b*c*r*ρ*σ≤bill r P S V W ρ σ := by
  have := mul_le_mul_of_nonneg_right j₀.path p
  have := mul_le_mul_of_nonneg_right j₀.cross
    (mul_nonneg (mul_nonneg j₀.rate p) g₀)
  have := mul_nonneg (show 0≤V by have := j₀.bend;have := j₀.middle;have := j₀.left;grind) g₀
  have := j₀.origin;unfold bill;grind

theorem high (v : 0<K) (dp : 0<D) (q₀ : D=b ∨ K*r*D^2=1)
    (a : K*D≤3*ρ) (u : K*D≤3*σ) :
    K*b*c≤9*bill r P S V W ρ σ := by
  have e := mul_pos v dp
  have p : 0≤ρ := by grind
  have w : 0≤σ := by grind
  have y := j₀.left;have z := j₀.middle;have g := j₀.unit
  have h := mul_pos y (show 0<c by grind)
  have i := mul_nonneg (le_of_lt h) j₀.rate
  have l := j₀.lower p w
  have := mul_nonneg i (mul_nonneg p w)
  rcases q₀ with f|f
  · have := mul_le_mul_of_nonneg_left (show c≤1 by grind) (le_of_lt e)
    subst D;grind
  have := mul_le_mul_of_nonneg_left (mul (le_of_lt e) (le_of_lt e) a u) i
  have := congrArg (fun t:R => K*b*c*t) f;grind

theorem upper (i₀ : 0<r) (t₀ : 4*r≤1) (p : 0<ρ) (v : 0<σ)
    (a : ρ≤X) (u : σ≤X) :
    bill r P S V W ρ σ ≤ 2+4*X+2*b*c*r*X^2 := by
  obtain ⟨l,j,m,h⟩ := j₀.low i₀ t₀
  have := mul_le_mul_of_nonneg_right j (le_of_lt p)
  have := mul_le_mul_of_nonneg_right m (le_of_lt v)
  have cp : 0<c := lt_of_lt_of_le j₀.left j₀.middle
  have := mul (le_of_lt (lt_of_lt_of_le (mul_pos j₀.left cp) j₀.cross))
    (le_of_lt (mul_pos p v)) h (mul (le_of_lt p) (le_of_lt v) a u)
  have := mul_le_mul_of_nonneg_left this (le_of_lt i₀)
  unfold bill;grind
end Bounds

namespace Scales
variable (p : Scales k b K q N Z)
include p

theorem cheap (h : Bounds b c r P S V W) (l : 0<r) (u : 4*r≤1)
    (eq : 4*K*r*N*(Z (i+1))^2=1)
    (a : 0<ρ) (x : ρ≤10*K*Z (i+1)) (j₀ : 0<σ) (y : σ≤10*K*Z (i+1)) :
    10*q*bill r P S V W ρ σ<K*b*c := by
  have v := mul_le_mul_of_nonneg_left (h.upper l u a j₀ x y) (le_of_lt p.np)
  have z := h.unit;have m := h.middle
  have f : 0<K*b*c := mul_pos (mul_pos p.kp p.left) (lt_of_lt_of_le p.left m)
  have i₀ : 2*N≤K*b*c := by
    have := mul_le_mul_of_nonneg_left m (le_of_lt (mul_pos p.kp p.left))
    have := mul_le_mul_of_nonneg_right p.big (le_of_lt p.np)
    have := p.deposit;have := p.np;grind
  have y₀ : 4*N*Z (i+1)≤b := by rw [p.ratio];exact p.bound i
  have u₀ := mul_le_mul_of_nonneg_left y₀ (le_of_lt p.kp)
  have := mul_le_mul_of_nonneg_left (show 1≤2*c by grind) (le_of_lt (mul_pos p.kp p.left))
  have := congrArg (fun t:R => 50*K*b*c*t) eq
  rw [p.depth] at v i₀ u₀ this
  grind
end Scales
end Robust
