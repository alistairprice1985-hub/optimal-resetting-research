import ReflectArea

/-!
# Adaptive second difference at constant speed

The index 2*i+2 in the coefficient ratio starts at four. Work in physical
lengths a and t=|d|, so no normalization or division by t occurs. The seed
is an even polynomial H of degree 2*i+4, with zero integral over [t,a] and
H(t)+H(a)=0. Its first and second primitives from zero are odd and total.

The reflection argument uses only Rolle's theorem. The even derivatives
of the derivative of the reflected odd polynomial, up to positive scalars,
form the tower in ReflectWave. Three alternating weak signs ending with a
nonpositive sample force an ordered triple of strict signs (-,+,-) among
the tower values at zero. ReflectConvex rules this out by taking successive
differences of the normalized coefficients. The known two zeros therefore
force the reflected derivative to be positive past the outer contact.

ReflectSign and ReflectArea convert this sign constraint to a strict
integrated margin. ReflectBridge and ReflectWeights apply the margin to
the physical transfer numerator. The two conclusions below expose both
the uniform inequality and its immediate implication for increments.
-/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


/-- The weights depend on the two arm lengths and the coefficient index.
    One pair works for all junction locations simultaneously. -/
theorem inequality (hc : CompleteUnit R) (ap : 0<a) (dl : -a≤d) (du : d≤a)
    (i₀ : 1≤i) :
    ∃ A C : R, 0<A ∧ 0<C ∧ ∀ p:R, -1≤p → p≤1 →
      C*(ratio a d p (2*i+4)-ratio a d p (2*i+2)) <
      A*(ratio a d p (2*i+6)-ratio a d p (2*i+4)) := by
  obtain ⟨t,u,v,z⟩ : ∃ t, 0≤t ∧ t≤a ∧ (d=t ∨ d= -t) := by
    by_cases l : 0≤d
    · exact ⟨d,l,du,.inl rfl⟩
    exact ⟨-d,by grind,by grind,.inr (by grind)⟩
  obtain ⟨B,C,s₀⟩ := seed hc u v ap (2*i)
  refine ⟨weight a d (i+2),C*weight a d i,weightPos ap d _,mul_pos s₀.cp (weightPos ap d _),?_⟩
  intro p l h
  have w := swing ap s₀.cp z s₀.anti ((s₀.paid hc i₀).blendPos z l h)
  grind

theorem rise (hc : CompleteUnit R) (ap : 0<a) (dl : -a≤d) (du : d≤a)
    (pl : -1≤p) (pu : p≤1) (i₀ : 1≤i)
    (h : ratio a d p (2*i+2)≤ratio a d p (2*i+4)) :
    ratio a d p (2*i+4)<ratio a d p (2*i+6) := by
  obtain ⟨A,C,y,z,u⟩ := inequality hc ap dl du i₀
  have := mul_nonneg (le_of_lt z) (show 0≤ratio a d p (2*i+4)-ratio a d p (2*i+2) by grind)
  have := u p pl pu
  apply (mul_lt_mul_iff_of_pos_left y).mp
  grind

#print axioms inequality
#print axioms rise
end Reflect
