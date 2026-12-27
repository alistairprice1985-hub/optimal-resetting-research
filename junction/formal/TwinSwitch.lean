import CoexistTransition
import ShortSlope
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}


def Admissible (x:R) := 17≤100*x ∧ x≤1
theorem Admissible.pos (p : Admissible x) : 0<x := by unfold Admissible at p;grind

def Change (f:R → R) :=
  ∀ x y δ, Admissible x → Admissible y → 0≤δ → δ≤1 → x≤y+δ →
    f x≤(1+168*δ)*f y

theorem gap (a₀ : 0≤a) (w₀ : a<b) (xp : 0<x) :
    ∃ d:R, 0<d ∧ d≤1 ∧ d<x ∧ (1+168*d)*a<b := by
  obtain ⟨u,j,l,m⟩ := smaller (show 0<b-a by grind) xp
  by_cases h : 0<a
  · let A := 1+168*a
    have p : 0<A := by unfold A;grind
    have q : 0<A⁻¹*u := mul_pos (inv_pos_iff.mpr p) j
    obtain ⟨d,i,v,y⟩ := smaller q (show (0:R)<1 by grind)
    have z := mul_lt_mul_of_pos_left v p
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show A≠0 by grind),Semiring.one_mul] at z
    unfold A at z
    have := mul_pos i h;exact ⟨d,i,by grind,by grind,by grind⟩
  obtain ⟨d,i,u₀,v⟩ := smaller xp (show (0:R)<1 by grind)
  exact ⟨d,i,le_of_lt v,u₀,by rw [show a=0 by grind];grind⟩

theorem cross (hc : CompleteUnit R) (a₀ : 100*a=17)
    (m : Change f) (n : Change g)
    (nn : ∀ x, Admissible x → 0≤f x ∧ 0≤g x)
    (l : f a<g a) (h : g 1<f 1) : ∃ x, Admissible x ∧ f x=g x := by
  let B := fun x:R => 0≤x ∧ (x≤a ∨ (x≤1 ∧ f x≤g x))
  obtain ⟨x,⟨x₀,x₁⟩,u,v⟩ := Coexist.sup hc (show (0:R)<1 by grind) B
    (by unfold B;grind) (by intro x k;unfold B at k;unfold Coexist.Inside;grind)
  have z := u a (by unfold B;grind)
  have d : Admissible x := by unfold Admissible;grind
  obtain ⟨i,j⟩ := nn x d
  refine ⟨x,d,?_⟩
  by_cases k : f x<g x
  · obtain ⟨w,o,s,t,r⟩ := gap i k (show 0<1-x by grind)
    have e₀ : Admissible (x+w) := by unfold Admissible;grind
    have := m _ _ w e₀ d (le_of_lt o) s (le_refl _)
    have := n _ _ 0 d e₀ (le_refl _) zero_le_one (by grind)
    have := u (x+w) (by unfold B;grind);grind
  by_cases q₀ : g x<f x
  · obtain ⟨w,o,s,t,r⟩ := gap j q₀ (show 0<x-a by grind)
    obtain ⟨y,⟨y₀,y₁⟩,e₁⟩ := v w o
    have j₀ : y≤x := u y ⟨y₀,y₁⟩
    have y₂ : Admissible y := by unfold Admissible;grind
    have := m _ _ w d y₂ (le_of_lt o) s (by grind)
    have := n _ _ 0 y₂ d (le_refl _) zero_le_one (by grind)
    have := mul_le_mul_of_nonneg_left (show f y≤g x by grind) (show 0≤1+168*w by grind)
    grind
  grind
#print axioms cross
end Twin
