import PositionFineLedger
import FineSelection

/-! The interval construction uses the true frequency d in each physical
rate, but imposes signs only on the smaller band belonging to d₀. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

open Brouwer (Scalar Box)
variable {θ : Nat → R} {F₀ : Nat → Nat → R}
variable {σ L₁ L₂ ε₀ : R}

namespace Precise
variable {κ ℓ T Δ : R} {G₀ : Join.Grid E₀ n z d s L ε}

open Fine Prism.JunctionLink

structure Scale (n : Nat) (d₀ d t B : R) : Prop where
  tiny : 32*d≤1
  inner : 32*d₀≤1
  dp : 0<d
  tp : 0<t
  bp : 0<B
  subset : ∀ {y},band d₀ n y → band d n y

theorem scale (o : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b) :
    Scale n d₀ d t B :=
  ⟨o.tiny,o.growth.tiny,o.dp,o.growth.tp,lt_of_lt_of_le zero_lt_one o.base,
    fun j => o.bandIn j⟩

variable {V₁ : (Nat → R) → R → R}
theorem settle (hc : CompleteUnit R) (g : Scale n d₀ d t B)
    (u : Budget n k σ) (a : Centres n k σ τ)
    (s₁ : ∀ θ,Box k θ → Slide (costDifference b B (V₁ θ)) B)
    (c₀ : ∀ r,0<r → Scalar k (Box k) (fun θ => costDifference b B (V₁ θ) r))
    (der : ∀ θ,Box k θ → ∃ g,Short.D (costDifference b B (V₁ θ)) g)
    (signs : ∀ θ,Box k θ → Signs τ θ n k d₀ d t b B σ (V₁ θ)) :
    ∃ θ,Box k θ ∧ Intervals τ k d t b B σ (V₁ θ) := by
  have w (i) (v : i<k) := edges u (a.arc i v) g.tiny (le_of_lt g.dp) g.tp
  have l (i) (v : i<k) : 0<rate t d (τ i-σ) ∧ rate t d (τ i-σ)<rate t d (τ i+σ) :=
    ⟨(w i v).1,lt_trans (w i v).2.1 (w i v).2.2⟩
  apply tune hc g.bp l s₁ c₀ der
  · intro θ hθ i v off r ri rj
    have p:=lt_of_lt_of_le (l i v).1 ri
    have o:=a.arc i v
    have :=u.pos
    have ln:=(o.window u g.inner (y:=τ i-σ) (le_refl _) (by grind)).1
    have rn:=(o.window u g.inner (y:=τ i+σ) (by grind) (le_refl _)).2.1
    obtain ⟨y,li,r₀,e⟩:=rateClosed hc g.tp ln rn (by grind) p ri rj
    have j:=((signs θ hθ).high y (o.window u g.inner li r₀) (a.free u v li r₀ off)).1
    rw [e] at j
    exact mul_nonneg (le_of_lt p) (by grind)
  intro θ hθ i v on₀
  have j:=(signs θ hθ).low i v on₀
  obtain ⟨pos,l₁,h₁⟩:=w i v
  refine ⟨_,le_of_lt l₁,le_of_lt h₁,?_⟩
  have :=mul_nonneg (le_of_lt (lt_trans pos l₁)) (show 0≤B-b*V₁ θ (rate t d (τ i)) by grind)
  unfold costDifference;grind (ematch := 0)
theorem internalCover (u : Budget n k σ) (a : Centres n k σ τ)
    (g : Scale n d₀ d t B)
    (h₀ : Signs τ θ n k d₀ d t b B σ M₀)
    (tuned : Intervals τ k d t b B σ M₀)
    (j : band d₀ n y) : B≤b*M₀ (rate t d y) := by
  by_cases p : ∃ i,i<k ∧ τ i-σ≤y ∧ y≤τ i+σ
  · obtain ⟨i,m,l,r⟩:=p
    have v:=a.arc i m
    have :=u.pos
    have v₀:=v.window u g.inner (y:=τ i-σ) (le_refl _) (by grind)
    have v₁:=v.window u g.inner (y:=τ i+σ) (by grind) (le_refl _)
    obtain ⟨_,_,_,_,e⟩:=tuned i m
    have j₁:=e _ (rateWeak g.tp d v₀.1 l j.2.1) (rateWeak g.tp d j.1 r v₁.2.1)
    apply (mul_le_mul_iff_of_pos_left (bandRate (le_of_lt g.dp) g.tp (g.subset j))).mp
    unfold costDifference at j₁;grind (ematch := 0)
  apply le_of_lt (h₀.high y j ?_).1
  intro i v
  right
  have :=normSides (y-τ i)
  by_cases l : τ i-σ≤y ∧ y≤τ i+σ
  · exact False.elim (p ⟨i,v,l⟩)
  grind


#print axioms settle
#print axioms internalCover

end Precise
end Optical.Taper.Fixed

