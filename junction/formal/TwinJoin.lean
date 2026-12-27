import TwinBounds
import TwinMotion
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Twin
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat}
variable {P₀ S₀ V₀ W₀:R → R} {Φ : R → R → R}


def MinAt (f:R → R) (l h x:R) := l≤x ∧ x≤h ∧ ∀ y, l≤y → y≤h → f x≤f y

def Meet (f:R → R) :=
  ∃ x y, 0<x ∧ x<rate 18 ∧ rate 18<y ∧ f x=f y ∧ f x<f (rate 18) ∧
    f x<f 0 ∧ ∀ z, 0≤z → f x≤f z

variable (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (o : Panel P₀ S₀ V₀ W₀) (a₀ : ∀ p, Admissible p → Data E P₀ S₀ V₀ W₀ p (Φ p))
include hc e₀ o a₀

theorem minima (l : 0≤x) (v : x<y) :
    ∃ μ:R → R, (∀ p, Admissible p → MinAt (Φ p) x y (μ p)) ∧
    Change (fun p => Φ p (μ p)) := by
  have f₀ (p:R) : ∃ z, Admissible p → MinAt (Φ p) x y z := by
    by_cases j : Admissible p
    · obtain ⟨g,d⟩ := (a₀ p j).smooth
      obtain ⟨z,u⟩ := d.minimum hc l v
      exact ⟨z,fun _ => u⟩
    exact ⟨0,fun h => False.elim (j h)⟩
  let μ := fun p => Classical.choose (f₀ p)
  have m (p:R) (j : Admissible p) : MinAt (Φ p) x y (μ p) := Classical.choose_spec (f₀ p) j
  refine ⟨μ,m,?_⟩
  intro p q δ i₀ j h u a
  have s := m q j
  exact le_trans ((m p i₀).2.2 _ s.1 s.2.1)
    (move hc e₀ o a₀ _ (le_trans l s.1) p q δ i₀ j h u a)

theorem join : ∃ p, Admissible p ∧ Meet (Φ p) := by
  have u : 0<rate (18:R) := ratePos (by grind)
  have v : rate (18:R)<rate 10000 := rateStrict (by grind) (by grind)
  have w : rate (10000:R)<1000000000000000000 := by have := rateId (10000:R); have : (10000:R)^2=100000000 := (by grind); grind
  obtain ⟨μ,m,c⟩ := minima hc e₀ o a₀ (le_refl _) u
  obtain ⟨ν,n,d⟩ := minima hc e₀ o a₀ (le_of_lt u) (lt_trans v w)
  obtain ⟨a,h⟩ : ∃ a:R, 100*a=17 := ⟨17/100,divSolve (by grind) _⟩
  have low : Admissible a := by unfold Admissible;grind
  have high : Admissible (1:R) := by unfold Admissible;grind
  have left₀ : Φ a (μ a)<Φ a (ν a) := by
    obtain ⟨r,p,q,t⟩ := o.early e₀ (a₀ a low) h
    exact lt_of_le_of_lt ((m a low).2.2 r p q) (lt_trans t
      (o.beyond e₀ hc (a₀ a low) low (n a low).1))
  have right₀ (p:R) (j:Admissible p) : Φ p (ν p)<5005000000000000 :=
    lt_of_le_of_lt ((n p j).2.2 _ (le_of_lt v) (le_of_lt w)) (o.trial e₀ (a₀ p j) j)
  have t : Φ 1 (ν 1)<Φ 1 (μ 1) :=
    lt_trans (right₀ 1 high) (o.before e₀ hc (a₀ 1 high) (m 1 high).1 (m 1 high).2.1)
  have nn (p:R) (j:Admissible p) : 0≤Φ p (μ p) ∧ 0≤Φ p (ν p) := by
    have l := (m p j).1
    have h₀ := le_trans (le_of_lt u) (n p j).1
    have := (a₀ p j).growth _ l;have := (a₀ p j).growth _ h₀; grind
  obtain ⟨p,j,k₀⟩ := cross hc h c d nn left₀ t
  have k : Φ p (μ p)=Φ p (ν p) := k₀
  obtain ⟨a₁,a₂,a₃⟩ := m p j
  obtain ⟨b₁,b₂,b₃⟩ := n p j
  have := o.origin (a₀ p j) j
  have := o.wall e₀ (a₀ p j) j
  have := right₀ p j
  refine ⟨p,j,μ p,ν p,by grind,by grind,by grind,k,by grind,by grind,?_⟩
  intro r hr
  by_cases l : r≤rate 18
  · exact a₃ r hr l
  by_cases s : r≤1000000000000000000
  · rw [k];exact b₃ r (by grind) s
  have := (a₀ p j).growth r hr;grind
#print axioms join
end Twin
