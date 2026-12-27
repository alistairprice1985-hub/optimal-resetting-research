import RippleGrid
import RippleBlock

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

attribute [local instance] Classical.propDecidable
open Brouwer
variable {D₀ : Nat → R} {v₀ : Nat → R → R}

noncomputable def pot (x s : R) := if s<x then s else x

noncomputable def mix (v : Nat → R → R) (θ : Nat → R) (k : Nat) (x : R) :=
  Moments.partialSum (fun i => θ i*v i x) k

theorem mixBV (a : ∀ i, BV L (v₀ i)) (θ : Nat → R) (k : Nat) : BV L (mix v₀ θ k) := by
  induction k with
  | zero => exact Short.RI.fixed _ _
  | succ k ih => exact plusBV ih (scaleBV _ (a k))

theorem mixSub (v : Nat → R → R) (θ φ : Nat → R) (k : Nat) (x : R) :
    mix v θ k x-mix v φ k x=mix v (fun i => θ i-φ i) k x := by
  unfold mix
  induction k with
  | zero => simp only [Moments.partialSum];grind
  | succ k ih => simp only [Moments.partialSum];grind

theorem credit (p : Spacing M u) (h : 0<b) (r : a=u^2*b) (hx : 0<x) (hw : 0<W)
    (l : 0≤C) (j : -C≤v ∧ v≤C) (o : x≤a → v=0) (d : W*a<x → v=0) :
    -(2*M*W*C*(pot x a-pot x b))≤x*v ∧ x*v≤2*M*W*C*(pot x a-pot x b) := by
  have s := mul_lt_mul_of_pos_right p.square.1 h
  have h₁ : b<a := by grind
  by_cases e : x≤a
  · have t : 0≤pot x a-pot x b := by unfold pot;split <;>split <;>grind
    have := mul_nonneg (mul_nonneg (mul_nonneg (show 0≤2*M by have := p.mp;grind)
        (le_of_lt hw)) l) t
    rw [o e];grind
  rw [pot,if_pos (show a<x by grind),pot,if_pos (show b<x by grind)]
  have z := congrArg (fun t => t*b) p.square.2.2
  have q := congrArg (fun t => M*t) r
  have := mul_le_mul_of_nonneg_right p.square.2.1 (le_of_lt h)
  have := mul_lt_mul_of_pos_right p.big h
  have u₀ : a≤2*M*(a-b) := by grind
  have := mul_le_mul_of_nonneg_right u₀ (mul_nonneg (le_of_lt hw) l)
  by_cases m : W*a<x
  · rw [d m]
    have := mul_nonneg (le_of_lt (lt_trans h h₁)) (mul_nonneg (le_of_lt hw) l)
    grind
  have := mul_le_mul_of_nonneg_left j.1 (le_of_lt hx)
  have := mul_le_mul_of_nonneg_left j.2 (le_of_lt hx)
  have := mul_le_mul_of_nonneg_right (show x≤W*a by grind) l
  grind

theorem Grid.mixBound (p : Grid M u D₀ n) (q : ∀ i, Block E F (v₀ i) (D₀ i) C m)
    (cp : 0≤C) (l : ∀ i,i<k → -d≤θ i ∧ θ i≤d) (h : 0≤d) (x : R) :
    -(2*M*span R m*(d*C))≤mix v₀ θ k x ∧ mix v₀ θ k x≤2*M*span R m*(d*C) := by
  let Z := 2*M*span R m*(d*C)
  have g := mul_nonneg h cp
  have zp : 0≤Z := mul_nonneg (mul_nonneg (show 0≤2*M by have := p.mp;grind)
      (le_of_lt (span_pos _ _))) g
  by_cases hx : 0<x
  · have w (j : Nat) (s : j≤k) :
        -(Z*(pot x (D₀ 0)-pot x (D₀ j)))≤x*mix v₀ θ j x ∧
          x*mix v₀ θ j x≤Z*(pot x (D₀ 0)-pot x (D₀ j)) := by
      induction j with
      | zero => unfold mix;rw [Moments.partialSum];grind
      | succ j ih =>
        have r := ih (by omega)
        have t := l j (by omega)
        have c := (q j).cap x
        have v := credit p.toSpacing (p.pos (j+1)) (p.step j) hx (span_pos R m) g
          (Brouwer.Scalar.mulBound h cp t.1 t.2 c.1 c.2)
          (fun i => by rw [(q j).early x i];grind) (fun i => by rw [(q j).late x i];grind)
        unfold mix Z at *
        rw [Moments.partialSum]
        grind
    have i : pot x (D₀ 0)≤x := by unfold pot;split <;>grind
    have j : 0≤pot x (D₀ k) := by have := p.pos k;unfold pot;split <;>grind
    have := mul_le_mul_of_nonneg_left (show pot x (D₀ 0)-pot x (D₀ k)≤x by grind) zp
    have := w k (by omega)
    change -Z≤_ ∧ _≤Z
    constructor <;> apply (mul_le_mul_iff_of_pos_left hx).mp <;> grind
  have zero (j : Nat) : mix v₀ θ j x=0 := by
    unfold mix
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Moments.partialSum,ih,(q j).early x (by have := p.pos j;grind)]
      grind
  rw [zero];unfold Z at zp;grind

end Ripple

