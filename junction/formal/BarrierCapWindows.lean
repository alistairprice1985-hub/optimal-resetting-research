import BarrierCapCount
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {l : Nat→R} {T : R}
theorem Listed.ordered (o : Listed f M q n l) (i₀ : i<j) (j₀ : j<n) : l i<l j := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨r,a,b,_⟩ := o.gaps _ j₀
    by_cases e : i=j
    · rw [e];exact lt_trans a b
    exact lt_trans (ih (by omega) (by omega)) (lt_trans a b)

def Wide (l : Nat→R) (n k : Nat) :=
  ∀ i,2≤i → i+k<n → 5*l i<4*l (i+k)

theorem Wide.block (w : Wide l n k) (z₀ : 0<l 2) (h : 2+4*j*k<n) :
    2^j*l 2≤l (2+4*j*k) := by
  induction j with
  | zero => simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Semiring.pow_zero,Semiring.one_mul];exact le_refl _
  | succ j ih =>
    let a := 2+4*j*k
    have e : 2+4*(j+1)*k=a+k+k+k+k := by unfold a;rw [Nat.mul_succ,Nat.add_mul];omega
    rw [e] at h ⊢
    have i : 2≤a := by unfold a;omega
    have p := ih (show a<n by omega)
    change 2^j*l 2≤l a at p
    have t := w a i (by omega)
    have u := w (a+k) (by omega) (by omega)
    have v := w (a+k+k) (by omega) (by omega)
    have x := w (a+k+k+k) (by omega) h
    rw [Semiring.pow_succ]
    have z : 0≤l a := by
      have r := w a i (by omega)
      have nn : 0≤l 2 := le_of_lt z₀
      have := mul_nonneg (High.pow_nn (show (0:R)≤2 by grind) j) nn
      grind
    grind

theorem Listed.windows (o : Listed f M q n l) (p : Spacing f M T q ε)
    (w : Wide l n k) (tp : 0<T) (hp : 0<ε) (j₀ : T≤2^j*ε) :
    n≤2+4*(j+22)*k := by
  apply Classical.byContradiction
  intro bad
  have hn : 2+4*(j+22)*k<n := by omega
  have u := w.block (o.positive (i:=1) (by omega)) hn
  have a := (o.ratio p 1 (by omega) (by omega)).1
  have b := p.limit _ (o.positive (i:=1+4*(j+22)*k) (by omega))
    (o.contacts (1+4*(j+22)*k+1) (by omega)).2
  rw [show 1+4*(j+22)*k+1=2+4*(j+22)*k by omega] at b
  have d := mul_le_mul_of_nonneg_left a (High.pow_nn (show (0:R)≤2 by grind) (j+22))
  have e := mul_lt_mul_of_pos_left (lt_of_le_of_lt u b) tp
  rw [Semiring.pow_add] at d e
  grind
end BarrierCap
