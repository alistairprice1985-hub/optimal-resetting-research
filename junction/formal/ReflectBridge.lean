import ReflectWeights
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


/-- J even, nondecreasing on the positive axis. The growth from a to a+1
    pays strictly for the largest possible loss when moving t by at most 1. -/
structure Margin (a t:R) (J:R → R) : Prop where
  right : 0<a
  even : ∀ x, J (-x)=J x
  up : ∀ x y, 0≤x → x≤y → J x≤J y
  budget : ∃ z, 0≤z ∧ (z=0 ∨ z=t-1) ∧ J a+J t<J (a+1)+J z

theorem Margin.blendPos (m₀ : Margin a t J) (d₀ : d=t ∨ d= -t) (l : -1≤p)
    (u : p≤1) : 0<blend a d p J := by
  obtain ⟨z,k,h,b₀⟩ := m₀.budget
  have ap := m₀.right
  have low (p:R) (l : -1≤p) (u : p≤1) : J z≤J (d+p) := by
    by_cases j : 0≤d+p
    · exact m₀.up _ _ k (by grind)
    rw [←m₀.even (d+p)]
    exact m₀.up _ _ k (by grind)
  have high : J (a+p)≤J (a+1) := by
    by_cases j : 0≤a+p
    · exact m₀.up _ _ j (by grind)
    rw [←m₀.even (a+p)]
    exact m₀.up _ _ (by grind) (by grind)
  have e₀ : J d=J t := by rcases d₀ with j|j <;> rw [j];exact m₀.even t
  have := low p l u; have := low 1 (by grind) (le_refl _)
  unfold blend;grind

theorem swing (h : 0<a) (_c₀ : 0<C) (d₀ : d=t ∨ d= -t)
    (j : quart (2*i) 1 B C a+quart (2*i) 1 B C t=0)
    (l : 0<blend a d p (total (2*i) 1 B C)) :
    0 < weight a d (i+2)*(ratio a d p (2*i+6)-ratio a d p (2*i+4))-
       C*weight a d i*(ratio a d p (2*i+4)-ratio a d p (2*i+2)) := by
  rw [expand h] at l
  have := congrArg (fun x:R => x*ratio a d p (2*i+4)) (flatten d₀ j)
  grind

theorem trigger (h : 0<a) (c₀ : 0<C) (d₀ : d=t ∨ d= -t)
    (j : quart (2*i) 1 B C a+quart (2*i) 1 B C t=0)
    (l : 0<blend a d p (total (2*i) 1 B C))
    (u : ratio a d p (2*i+2)≤ratio a d p (2*i+4)) :
    ratio a d p (2*i+4)<ratio a d p (2*i+6) := by
  have z := swing h c₀ d₀ j l
  have := mul_nonneg (le_of_lt (mul_pos c₀ (weightPos h d i)))
    (show 0≤ratio a d p (2*i+4)-ratio a d p (2*i+2) by grind)
  apply (mul_lt_mul_iff_of_pos_left (weightPos h d (i+2))).mp
  grind
#print axioms trigger
end Reflect
