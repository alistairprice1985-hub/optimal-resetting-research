import ContrastIntegral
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
open Tower
variable {κ:Kernel L}

structure Band (κ:Kernel L) (n:Nat) (M:R) (f:R → R) : Prop where
  good : κ.I.good f
  pos : Nonneg L f
  low : Below L (mono n) (scale (fac n) f)
  upper : Below L f (scale (M*(fac n)⁻¹) (mono n))

theorem Band.primitive (p:Band κ n M f) :
    Band κ (n+1) M (κ.I.T f) := by
  refine ⟨κ.I.maps p.good,κ.I.nn p.good p.pos,
    Vol.primitive (k:=κ) p.good p.low,?_⟩
  intro x h
  have e := κ.I.compare p.good (κ.I.poly n) p.upper x h
  unfold scale at *
  rw [←κ.powers n x h]
  have u := Tower.pos (R:=R) n
  have v := Tower.pos (R:=R) (n+1)
  have a : ((fac (n+1):R))⁻¹*((n+1:Nat):R)=(fac n)⁻¹ := by
    apply le_antisymm
    all_goals
      apply (mul_le_mul_iff_of_pos_left u).mp
      have := Field.mul_inv_cancel (show (fac (n+1):R)≠0 by grind)
      have := Field.mul_inv_cancel (show (fac n:R)≠0 by grind)
      rw [fac] at v
      have := Field.mul_inv_cancel (show ((n+1:Nat):R)*fac n≠0 by grind)
      rw [show (fac (n+1):R)=((n+1:Nat):R)*fac n from rfl];grind
  rw [show M*(fac (n+1))⁻¹*(((n+1:Nat):R)*κ.I.T (mono n) x)=
    M*((fac (n+1))⁻¹*((n+1:Nat):R))*κ.I.T (mono n) x by grind,a]
  exact e

theorem Band.times (p:Band κ n M f) (u:∀ x,Inside L x → κ.w x≤K) :
    Band κ n (M*K) (wt κ.w f) := by
  refine ⟨κ.closed p.good,fun x h=>mul_nonneg (le_trans zero_le_one (κ.speed x h)) (p.pos _ h),?_,?_⟩
  · intro x h
    have := mul_le_mul_of_nonneg_right (κ.speed _ h) (p.pos x h)
    have := mul_le_mul_of_nonneg_left this (le_of_lt (Tower.pos (R:=R) n))
    have := p.low x h
    unfold wt scale;unfold scale at *;grind
  intro x h
  have := mul_le_mul_of_nonneg_right (u x h) (p.pos x h)
  have := mul_le_mul_of_nonneg_left (p.upper x h) (le_trans zero_le_one (le_trans (κ.speed _ h) (u _ h)))
  unfold scale wt;unfold scale at *;grind

theorem iterBound (u:∀ x,Inside L x → κ.w x≤K) (z:Band κ i 1 f) (n:Nat) :
    Band κ (2*n+i) (K^n) (iter κ.op f n) := by
  induction n with
  | zero => rw [show 2*0+i=i by omega,Semiring.pow_zero];exact z
  | succ n ih =>
    rw [show 2*(n+1)+i=2*n+i+1+1 by omega,Semiring.pow_succ]
    exact (ih.times u).primitive.primitive

theorem baseCos (κ:Kernel L) : Band κ 0 1 (mono 0) := by
  refine ⟨κ.I.poly 0,powerNN _ _,?_,?_⟩
  · intro x h;rw [scale,fac,Semiring.one_mul]
    exact le_refl _
  intro x h;rw [scale,fac,Field.inv_one,Semiring.one_mul,Semiring.one_mul]
  exact le_refl _

theorem baseSin (κ:Kernel L) : Band κ 1 1 (mono 1) := by
  have h : (fac 1:R)=1 := by rw [fac,fac,Semiring.natCast_succ,Semiring.natCast_zero];grind
  refine ⟨κ.I.poly 1,powerNN _ _,?_,?_⟩
  · intro x l;rw [scale,h,Semiring.one_mul];exact le_refl _
  intro x l;rw [scale,h,Field.inv_one,Semiring.one_mul,Semiring.one_mul]
  exact le_refl _

theorem Band.bounds (p:Band κ n M f) (h:Inside L x) :
    x^n*(fac n)⁻¹≤f x ∧ f x≤M*(x^n*(fac n)⁻¹) := by
  constructor
  · apply (mul_le_mul_iff_of_pos_left (Tower.pos n)).mp
    rw [show (fac n:R)*(x^n*(fac n)⁻¹)=x^n*((fac n:R)*(fac n)⁻¹) by grind,
      Field.mul_inv_cancel (by have := Tower.pos (R:=R) n;grind),Semiring.mul_one]
    exact p.low x h
  rw [show M*(x^n*(fac n)⁻¹)=M*(fac n)⁻¹*x^n by grind]
  exact p.upper _ h
end Contrast
