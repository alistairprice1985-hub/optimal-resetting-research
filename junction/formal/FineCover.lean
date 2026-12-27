import FineIntervals
import BoundaryTotal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar Box)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}
variable {P₀ T₀ V₀ W₀ : R → Jet R}
variable {F₀ : Nat → Nat → R}
variable {mode : Boundary.Design R}

theorem Margins.cover (u : Budget n k σ) (a : Centres n k σ τ)
    (g : Growth n H s D d t h B)
    (h₀ : Margins τ θ n k d t b B σ M₀)
    (tuned : Intervals τ k d t b B σ M₀)
    (j : band d n y) : B≤b*M₀ (rate t d y) := by
  by_cases p : ∃ i,i<k ∧ τ i-σ≤y ∧ y≤τ i+σ
  · obtain ⟨i,m,l,r⟩:=p
    have v:=a.arc i m
    have :=u.pos
    have v₀:=v.window u g.tiny (y:=τ i-σ) (le_refl _) (by grind)
    have v₁:=v.window u g.tiny (y:=τ i+σ) (by grind) (le_refl _)
    obtain ⟨_,_,_,_,e⟩:=tuned i m
    have j₁:=e _ (rateWeak g.tp d v₀.1 l j.2.1) (rateWeak g.tp d j.1 r v₁.2.1)
    apply (mul_le_mul_iff_of_pos_left (bandRate (le_of_lt g.dp) g.tp j)).mp
    unfold costDifference at j₁;grind (ematch := 0)
  apply le_of_lt (h₀.high y j ?_).1
  intro i v
  right
  have :=normSides (y-τ i)
  by_cases l : τ i-σ≤y ∧ y≤τ i+σ
  · exact False.elim (p ⟨i,v,l⟩)
  grind

theorem overall (hc : CompleteUnit R) (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (i : 0<b)
    (F₁ : Boundary.Shell G₀ 1 X B K b mode) (F₂ : Boundary.Shell G₀ c⁻¹ Y B K b mode)
    (q : Deck (2*n) (64*(t*α)) p)
    (z : Measured b c B C₀ S₀ Y₀ (F₁.Y p) (fun r => c*F₂.Y (fun _ => 0) r) M₀)
    (g : Growth n H s D d t h B) (j : 0<α) (u : α≤2) (v : ε≤t)
    (l : 1≤L) (e₀ : 1+24*B^2/b≤L^2)
    (inside : ∀ y,band d n y → B≤b*M₀ (rate t d y)) :
    ∀ r,0≤r → B≤b*M₀ r := by
  intro r hr
  by_cases f : r=0
  · rw [f];exact le_of_lt z.origin
  have k : 0<r:=by grind
  obtain ⟨x,y,o,eq,a₀⟩:=everyRate hc g.dp g.bp k g.energy
  by_cases m : L<x
  · exact le_of_lt (far path z i k (tailLarge i g.bp k eq l e₀ m))
  by_cases b₀ : 10000*(n:R)<d*x
  · exact le_of_lt (Boundary.exterior path i F₁ F₂ q z g j u v k o eq (by grind) b₀)
  rw [a₀]
  exact inside _ (o.bandIff.mpr (by grind))
#print axioms Margins.cover
#print axioms overall

end Fine

end Optical.Taper
