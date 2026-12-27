import BarrierCapSurvival
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {P S V W X Y : R → Jet R}
/-- The extension at zero is unrestricted. Only positive contacts and barriers
are used after possibly deleting the first contact. -/
structure Listed (f : R → R) (M q : R) (n : Nat) (x : Nat → R) : Prop where
  global : ∀ r,0<r → M≤f r
  contacts : ∀ i,i<n → 0≤x i ∧ f (x i)=M
  gaps : ∀ i,i+1<n → ∃ r,x i<r ∧ r<x (i+1) ∧ q*M≤f r

structure Spacing (f : R → R) (M T q ε : R) : Prop where
  limit : ∀ r,0<r → f r=M → r<288
  barrier : ∀ x y z,0<x → x<y → y<z → f x=M → f z=M → q*M≤f y →
    ε≤8000*T*z ∧ q*x≤z

variable {T : R} {l : Nat → R}
theorem Listed.positive (u : Listed f M q n l) (h : i+1<n) : 0<l (i+1) := by
  obtain ⟨_,a,b,_⟩ := u.gaps i h
  have := (u.contacts i (by omega)).1
  grind

theorem Listed.ratio (u : Listed f M q n l) (p : Spacing f M T q ε) (i : Nat)
    (pos : 0<i) (h : i+1<n) :
    ε≤8000*T*l (i+1) ∧ q*l i≤l (i+1) := by
  obtain ⟨y,a,b,c⟩ := u.gaps i h
  have s : 0<l i := by cases i with
                       | zero => omega
                       | succ j => exact u.positive (by omega)
  exact p.barrier _ _ _ s a b (u.contacts i (by omega)).2 (u.contacts _ h).2 c

theorem Listed.steps (u : Listed f M q n l) (p : Spacing f M T q ε)
    (qt : 1≤q) (h : 2+k<n) : q^k*l 2≤l (2+k) := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.one_mul];exact le_refl _
  | succ k ih =>
    have i := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0≤q by grind)
    have t := (u.ratio p (2+k) (by omega) h).2
    rw [Semiring.pow_succ]
    rw [show q^k*q*l 2=q*(q^k*l 2) by grind]
    exact le_trans i t

theorem Listed.budget (u : Listed f M q n l) (p : Spacing f M T q ε)
    (qt : 1≤q) (tp : 0<T) (h : 2+k<n) :
    q^k*ε<2304000*T := by
  have a := (u.ratio p 1 (by omega) (by omega)).1
  have v := u.steps p qt h
  have r : 0<l (2+k) := by
    rw [show 2+k=(1+k)+1 by omega]
    exact u.positive (by omega)
  have j := p.limit _ r (u.contacts _ h).2
  have d := mul_le_mul_of_nonneg_left a (High.pow_nn (show 0≤q by grind) k)
  have e := mul_lt_mul_of_pos_left (lt_of_le_of_lt v j) tp
  grind

theorem Listed.count (u : Listed f M q n l) (p : Spacing f M T q 1)
    (qt : 2≤q) (tp : 0<T) (h : T≤q^k) : n≤k+24 := by
  apply Classical.byContradiction
  intro bad
  have c := u.budget (k:=k+22) p (by grind) tp (by omega)
  rw [Semiring.pow_add] at c
  have i := Moments.pow_le (show (0:R)<2 by grind) qt 22
  have := mul_le_mul_of_nonneg_left i (High.pow_nn (show 0≤q by grind) k)
  grind
end BarrierCap
