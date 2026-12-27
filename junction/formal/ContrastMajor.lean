import ContrastBand
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}

variable {X₀ Y₀:Nat → R → R} {U₀ V₁:Nat → Nat → R → R}

variable {κ:Kernel L}
theorem powerOne (i:Nat) (p:0≤x) (q:x≤1) : x^i≤1 := by
  induction i with
  | zero=>rw [Semiring.pow_zero];exact le_refl _
  | succ i ih=>
    rw [Semiring.pow_succ]
    have := mul_le_mul_of_nonneg_right ih p
    grind

theorem cheapFac (i:Nat) : (Tower.fac i:R)⁻¹≤1 := by
  have t : (1:R)≤Tower.fac i := by
    induction i with
    | zero=>rw [Tower.fac];exact le_refl _
    | succ i ih=>
      rw [Tower.fac,Semiring.natCast_succ]
      have := mul_nonneg (Moments.cast_nn (R:=R) i) (le_trans zero_le_one ih)
      grind
  apply (mul_le_mul_iff_of_pos_right (Tower.pos i)).mp
  rw [Field.inv_mul_cancel (by grind)];grind

theorem legMajor (u:∀x,Inside L x → κ.w x≤2) (z:Band κ i 1 f)
    (h:Inside L x) (l:x≤1) (n:Nat) :
    coeff κ.op f x n≤2^n*x^i := by
  have g := ((iterBound u z n).bounds h).2
  apply le_trans g
  apply mul_le_mul_of_nonneg_left _ (High.pow_nn (by grind) _)
  have p := High.pow_nn h.1 (2*n+i)
  have t := mul_le_mul_of_nonneg_left (cheapFac (R:=R) (2*n+i)) p
  have w := mul_le_mul_of_nonneg_right (powerOne (2*n) h.1 l) (High.pow_nn h.1 i)
  rw [Semiring.pow_add] at t ⊢
  grind

theorem geomMajor (v:High.Sum (term F r) y) (p:∀n,F n≤2^n*x)
    (l:0≤x) (h:0≤r) (s:4*r≤1) : y≤2*x := by
  apply v.2
  intro n
  have a (k:Nat) : 0≤2^k*x*r^k := mul_nonneg
    (mul_nonneg (High.pow_nn (by grind) _) l) (High.pow_nn h _)
  suffices Moments.partialSum (term F r) n+2*(2^n*x*r^n)≤2*x from by have := a n;grind
  induction n with
  | zero=>rw [Moments.partialSum,Semiring.pow_zero,Semiring.pow_zero];grind
  | succ n ih=>
    rw [Moments.partialSum,Semiring.pow_succ,Semiring.pow_succ]
    have := mul_le_mul_of_nonneg_right (p n) (High.pow_nn h n)
    have := mul_le_mul_of_nonneg_left s (a n)
    unfold term at *
    grind

theorem cosMajor (hc:CompleteUnit R) (u:∀x,Inside L x → κ.w x≤2)
    {A B:R → R → R} (p:Vol.Pair κ A B) (h:Inside L x) (l:x≤1)
    (q:0≤r) (s:4*r≤1) : A r x≤2 ∧ B r x≤2*x := by
  have c := geomMajor (p.cos.represent hc p.cos h r q)
    (legMajor u (baseCos κ) h l) (High.pow_nn h.1 _) q s
  have d := geomMajor (p.sin.represent hc p.cos h r q)
    (legMajor u (baseSin κ) h l) (High.pow_nn h.1 _) q s
  rw [Semiring.pow_zero] at c
  rw [Semiring.pow_one] at d
  exact ⟨by grind,d⟩
end Contrast
