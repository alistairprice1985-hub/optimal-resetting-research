import FixedTaperScales

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

/-- With the same lower bound on each normalized load, only the sum of
the two linear coefficients enters the large-frequency comparison. -/
theorem high (i : 0≤δ) (j : 2*δ≤1) (c : 400*δ<r) (a₀ : 12+r≤12*A)
    (l : 0≤s) (m : 0≤v) (p : 2≤s+v) (x₀ : 2≤x)
    (h : (x-1)*(1-δ)≤u) (k : (x-1)*(1-δ)≤w) :
    x^2-1<poly s v A u w := by
  have t : 0<x-1 := by grind
  have z := mul_pos t (show 0<1-δ by grind)
  have q := polyMono l m (show 0≤A by grind) (le_of_lt z) (le_of_lt z) h k
  have d := mul_lt_mul_of_pos_right (highFactor i j c a₀) (mul_pos t t)
  have y := mul_le_mul_of_nonneg_right p (le_of_lt z)
  have := mul_nonneg (mul_nonneg i (le_of_lt t)) (show 0≤x-2 by grind)
  have := mul_nonneg i (le_of_lt t)
  unfold poly at q ⊢;grind

theorem low (gp : 0<g) (qg : 1≤2*g*q)
    (l : 0≤s) (m : g≤v) (a₀ : 1≤A) (hr : 0<r) (j : 0≤u) (k : 0≤w)
    (h : 8*e₀*r≤u) (d : e₀*q*r≤1 → 8*q*r≤w)
    (z : 1≤e₀*q*r → 8≤e₀*w) :
    r<poly s v A u w := by
  have y := mul_nonneg l j
  have i := mul_le_mul_of_nonneg_right m k
  have p := mul_nonneg (le_of_lt gp) k
  have t := mul_nonneg j k
  have b := mul_le_mul_of_nonneg_right a₀ t
  unfold poly
  by_cases d₀ : e₀*q*r≤1
  · have :=mul_le_mul_of_nonneg_left (d d₀) (le_of_lt gp)
    have :=mul_le_mul_of_nonneg_right qg (le_of_lt hr)
    grind
  have :=mul_le_mul_of_nonneg_right (z (by grind)) (le_of_lt hr)
  have :=mul_le_mul_of_nonneg_right h k
  grind

variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem Setup.beyond (v : 1<x) (eq : B*r=x^2-1) (cost : 10000*(n:R)<d*x) :
    2≤x ∧ 400*charge t n<r := by
  have l:=u₀.growth.big
  have u:=u₀.tiny
  have k:=u₀.dp
  have w:=mul_le_mul_of_nonneg_right (show d≤1 by grind) (show 0≤x by grind)
  have j : 0<10000*(n:R) := by grind
  have a:=mul_lt_mul_of_pos_left cost j
  have b:=mul_lt_mul_of_pos_right cost (lt_trans j cost)
  have h₀ : d^2≤1 := by
    have :=mulWeak (le_of_lt k) (le_of_lt k) (show d≤1 by grind) (show d≤1 by grind)
    grind
  have p:=u₀.growth.n_sq
  have z : 400*2048*(n:R)^2<d^2*(x^2-1) := by grind
  have r₀ : t*(d^2*(x^2-1))=r := by
    rw [←eq,show t*(d^2*(B*r))=B*t*d^2*r by grind,u₀.energy,Semiring.one_mul]
  have :=mul_lt_mul_of_pos_left z u₀.growth.tp
  unfold charge;grind

end Optical.Taper.Fixed
