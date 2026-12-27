import RipplePay
import BrouwerCompact

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

open Brouwer
variable {D₀ : Nat → R}

structure Grid (M u : R) (D : Nat → R) (n : Nat) : Prop extends Spacing M u where
  width : (2:R)^n=1024*M
  pos : ∀ i,0<D i
  step : ∀ i,D i=u^2*D (i+1)

def blend (E : R → R) (D θ : Nat → R) (n k : Nat) (z : R) :=
  Moments.partialSum (fun i => θ i*pulse E n (z*D i)) k

def Quiet (u : R) (D θ : Nat → R) (k : Nat) (z : R) :=
  ∀ i,i<k → θ i=0 ∨ u*(z*D i)≤1 ∨ u≤z*D i

namespace Grid
variable (p : Grid M u D₀ n)
include p

theorem descend (l : i≤j) : D₀ j≤D₀ i := by
  induction j with
  | zero => rw [show i=0 by omega];exact le_refl _
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h];exact le_refl _
    have a := mul_lt_mul_of_pos_right p.square.1 (p.pos (j+1))
    rw [←p.step] at a
    have := ih (by omega)
    grind

theorem center (e₀ : Exponential E) (z₀ : 0<z) (l : Brouwer.Box k θ)
    (hi : i<k) (h : θ i=1) (a : z*D₀ i=1) :
    1≤8*blend E D₀ θ n k z := by
  have g (j : Nat) (hj : j<k) := mul_nonneg (l.2 j hj).1
    (positive e₀ n (le_of_lt (mul_pos z₀ (p.pos j))))
  unfold blend
  have t (j : Nat) (r : i<j) (s : j≤k) :
      1≤8*Moments.partialSum (fun j => θ j*pulse E n (z*D₀ j)) j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [Moments.partialSum]
      by_cases u : i=j
      · subst j
        have v : 0≤Moments.partialSum (fun j => θ j*pulse E n (z*D₀ j)) i :=
          Count.sum_nn (fun t ht => g t (by omega))
        rw [h,a]; have := hit e₀ n;grind
      have := ih (by omega) (by omega)
      have := g j (by omega)
      grind
  exact t k hi (by omega)

theorem outside (e₀ : Exponential E) (z₀ : 0<z) (l : Brouwer.Box k θ)
    (a : Quiet u D₀ θ k z) : 4096*blend E D₀ θ n k z≤1 := by
  have t (j : Nat) (s : j≤k) :
      8192*M*blend E D₀ θ n j z≤pay M u (z*D₀ 0)-pay M u (z*D₀ j) := by
    induction j with
    | zero => unfold blend; rw [Moments.partialSum];grind
    | succ j ih =>
      have w := ih (by omega)
      have r : z*D₀ j=u^2*(z*D₀ (j+1)) := by rw [p.step j];grind
      have v := p.quiet (mul_pos z₀ (p.pos j)) (mul_pos z₀ (p.pos (j+1))) r e₀ p.width
        (l.2 j (by omega)).2 (a j (by omega))
      unfold blend at *
      rw [Moments.partialSum]
      grind
  have := t k (by omega)
  have := p.range (mul_pos z₀ (p.pos 0))
  have := p.range (mul_pos z₀ (p.pos k))
  apply (mul_le_mul_iff_of_pos_left p.mp).mp;grind

end Grid
end Ripple

