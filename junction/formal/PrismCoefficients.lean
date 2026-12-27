import PrismFrame
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Short.Vol
variable {op : Op L} {κ : Kernel L}

theorem propagate (q : op.good f)
    (p : Below L (op.T f) (Short.Vol.scale A f)) (i : Nat) :
    Below L (iter op f (i+1)) (Short.Vol.scale A (iter op f i)) := by
  induction i with
  | zero => exact p
  | succ i h => exact op.compare (admissible q _) (admissible q _) h

theorem upperPower (p : κ.I.good f) (q : Below L f (Short.Vol.scale A (mono n)))
    (hx : Inside L x) :
    ((n+1:Nat):R)*κ.I.T f x ≤ A*mono (n+1) x := by
  have h := κ.I.compare p (κ.I.poly n) q x hx
  have t := mul_le_mul_of_nonneg_left h (Moments.cast_nn (n+1))
  unfold Short.Vol.scale at t
  rw [←κ.powers _ _ hx]
  grind

theorem response (p : ∀ x,Inside L x → κ.w x≤K) (h : L≤1)
    (d : 0<D) (j : ((n+1:Nat):R)*((n+2:Nat):R)=D)
    (hx : Inside L x) : D*κ.op.T (mono n) x≤K*mono n x := by
  have a : Below L (wt κ.w (mono n)) (Short.Vol.scale K (mono n)) := by
    intro z u
    exact mul_le_mul_of_nonneg_right (p z u) (powerNN L n z u)
  let B : R := ((n+1:Nat):R)
  have y : 0<B := Moments.cast_pos _
  have b : Below L (κ.I.T (wt κ.w (mono n))) (Short.Vol.scale (B⁻¹*K) (mono (n+1))) := by
    intro z u
    have e := upperPower (κ.closed (κ.I.poly n)) a u
    apply (mul_le_mul_iff_of_pos_left y).mp
    unfold Short.Vol.scale
    rw [←Semiring.mul_assoc,←Semiring.mul_assoc,Field.mul_inv_cancel (show B≠0 by grind),
      Semiring.one_mul]
    exact e
  have t := mul_le_mul_of_nonneg_left
    (upperPower (κ.I.maps (κ.closed (κ.I.poly n))) b hx) (le_of_lt y)
  rw [←Semiring.mul_assoc B (B⁻¹*K),←Semiring.mul_assoc B B⁻¹,
    Field.mul_inv_cancel (show B≠0 by grind),Semiring.one_mul] at t
  have e : x^2≤1 := by
    have := YLow.product hx.1 hx.1 (le_trans hx.2 h) (le_trans hx.2 h)
    grind
  have z := mul_le_mul_of_nonneg_left e (mul_nonneg
    (show 0≤K by have := p x hx; have := κ.speed x hx; grind) (powerNN L n x hx))
  rw [←j,Semiring.mul_assoc]
  apply le_trans t
  unfold mono at *
  rw [Semiring.pow_succ,Semiring.pow_succ]
  grind

theorem ratio (p : ∀ x,Inside L x → κ.w x≤K) (l : 0≤L) (h : L≤1)
    (d : 0<D) (j : ((n+1:Nat):R)*((n+2:Nat):R)=D) (i : Nat) :
    D*coeff κ.op (mono n) L (i+1)≤K*coeff κ.op (mono n) L i := by
  have u : Below L (κ.op.T (mono n)) (Short.Vol.scale (D⁻¹*K) (mono n)) := by
    intro x hx
    apply (mul_le_mul_iff_of_pos_left d).mp
    unfold Short.Vol.scale
    rw [←Semiring.mul_assoc,←Semiring.mul_assoc,Field.mul_inv_cancel (show D≠0 by grind),
      Semiring.one_mul]
    exact response p h d j hx
  have y := mul_le_mul_of_nonneg_left (propagate (κ.op.poly n) u i _ (endpoint l)) (le_of_lt d)
  unfold Short.Vol.scale at y
  rw [←Semiring.mul_assoc D (D⁻¹*K),←Semiring.mul_assoc D D⁻¹,
    Field.mul_inv_cancel (show D≠0 by grind),Semiring.one_mul] at y
  exact y

end Prism
