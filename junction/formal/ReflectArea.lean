import ReflectSign
import ReflectBridge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


theorem area (hc : CompleteUnit R) (h : Smooth J F) (r : 0<w)
    (q : ∀ x, 0<x → x<w → F (t-x)<F (a+x)) :
    J a+J t<J (a+w)+J (t-w) := by
  have j := ((h a 1).add (h t (-1))).strict hc (le_refl _) r (by
    intro x i l
    rw [show a+1*x=a+x by grind,show t+ -1*x=t-x by grind]
    have := q x i l;grind)
  rw [show a+1*0=a by grind,show t+ -1*0=t by grind,
    show a+1*w=a+w by grind,show t+ -1*w=t-w by grind] at j
  exact j

namespace Seed
variable (d₀ : Seed (2*i) t a B C) (hc : CompleteUnit R)
include d₀ hc

theorem increasing (i₀ : 1≤i) (l : 0≤x) (u : x≤y) :
    total (2*i) 1 B C x≤total (2*i) 1 B C y :=
  weak hc (smoothTotal (2*i) 1 B C).basic l u
    (fun _ j _ => d₀.nonnegative hc i₀ (le_trans l (le_of_lt j)))

theorem strictPayment (p : 0<w) (u : w≤t) :
    total (2*i) 1 B C a+total (2*i) 1 B C t <
    total (2*i) 1 B C (a+w)+total (2*i) 1 B C (t-w) :=
  area hc (smoothTotal (2*i) 1 B C) p
    (fun _ l j => d₀.reflectOdd hc l (le_trans (le_of_lt j) u))

theorem paid (i₀ : 1≤i) : Margin a t (total (2*i) 1 B C) := by
  refine ⟨d₀.ap,evenTotal i 1 B C,fun _ _ p u => d₀.increasing hc i₀ p u,?_⟩
  have t₀ := d₀.low
  have a₀ := d₀.ap
  by_cases h : 1≤t
  · exact ⟨t-1,by grind,.inr rfl,d₀.strictPayment hc zero_lt_one h⟩
  refine ⟨0,le_refl _,.inl rfl,?_⟩
  by_cases j : 0<t
  · have q := d₀.strictPayment hc j (le_refl _)
    rw [show t-t=0 by grind] at q
    have := d₀.increasing hc i₀ (show 0≤a+t by grind) (by grind : a+t≤a+1)
    grind
  have eq : t=0 := by grind
  have q := (smoothTotal (2*i) 1 B C).basic.strict hc (le_of_lt a₀)
    (show a<a+1 by grind) (by
      intro x p _
      have y := (smoothOdd (2*i) 1 B C).basic.strict hc (le_of_lt a₀) p
        (fun z l _ => d₀.far hc i₀ (by grind))
      exact lt_of_le_of_lt (d₀.nonnegative hc i₀ (le_of_lt a₀)) y)
  rw [eq];grind
end Seed
#print axioms Seed.paid
end Reflect
