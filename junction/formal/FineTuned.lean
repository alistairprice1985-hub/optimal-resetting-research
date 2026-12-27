import FineSelection
import FineSample
import JunctionLinkZero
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

open Prism.JunctionLink Arbor
def Visible (mode : Boundary.Design R) (hc : CompleteUnit R) (b c X Y K : R) (k : Nat) (q : R) :=
  ∃ w v:R → R,mode.accepts w ∧ mode.accepts v ∧ ∃ g : Medium flat w v b c X Y K,
    Robust.Selected k q (physicalMean g hc)

theorem carry (p : Robust.Selected k x f) (u : ∀ r,0≤r → f r=g r) : Robust.Selected k x g := by
  obtain ⟨w,l,h⟩:=p
  refine ⟨w,?_,?_⟩
  · intro i v
    have j:=l i v
    refine ⟨j.1,?_⟩
    intro y r
    rw [←u _ j.1,←u _ r]
    exact j.2 y r
  intro i j a s
  obtain ⟨e,y,p,r,z⟩:=h i j a s
  have m:=(l i (by omega)).1
  exact ⟨e,y,p,r,by rw [←u _ m,←u _ (le_trans m (le_of_lt p))];exact z⟩

theorem tuned (hc : CompleteUnit R) (bp : 0<b) (cp : 0<c) (unit : b+c=1)
    (path : Path b c (kernel hc (uniform R))
      (kernel hc (regSuffix (uniform R) (le_of_lt bp) unit)) C₀ S₀ X₀ Y₀)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (m : FieldData (band d n) δ n P s₀ V A₀ b α h)
    (a : Aligned b c d t n C₀ S₀ Y₀ P s₀ V A₀)
    (w : Window (band d n) δ n D d t h)
    (g : Growth n H s D d t h B) (f : Supply n s d t α ε e)
    (v : 10000*(n:R)≤d*L)
    (F₁ : Boundary.Shell G₀ 1 X B K b mode) (F₂ : Boundary.Shell G₀ c⁻¹ Y B K b mode)
    (u : Budget n k σ) (nodes : Centres n k σ τ) (h₀ : Rows τ k n F₀)
    (base₀ : Base (band d n) n (t*α) (ideal d b t P s₀ V A₀) p)
    (l : 1≤L) (e₀ : 1+24*B^2/b≤L^2) :
    Visible mode hc b c X Y K k (1+σ^13) := by
  let U:=shift p (t*α) σ F₀ k
  have ap:0<α:=by have :=m.pos;grind
  have z:=mul_pos g.tp ap
  have q₀:=Deck.null (n:=2*n) (show 0≤64*(t*α) by grind)
  have q₁ (θ) (v : Box k θ) : Deck (2*n) (64*(t*α)) (U θ) :=
    h₀.shifted u v base₀.good z
  obtain ⟨V₁,h₁⟩:=samples hc bp cp unit path id F₁ F₂ q₁
  have signs (θ) (j : Box k θ) :=
    margins path m a w g f v F₁ F₂ u nodes h₀ base₀ j (h₁ θ j).1
  have ct (r) (hr : 0<r) := familyScalar (U:=U) F₁ (fun i _ =>shiftCont _ _ _ _ _ _)
    q₁ (fun θ j =>(h₁ θ j).1) hr
  obtain ⟨θ,vθ,p₀⟩:=meet hc g u nodes (V₁:=V₁) (b:=b)
    (fun θ j => by obtain ⟨_,_,x,_⟩:=(h₁ θ j).2;exact x) ct
    (fun θ j => by obtain ⟨_,_,_,x⟩:=(h₁ θ j).2;exact x) signs
  obtain ⟨meas,md,res,_⟩:=h₁ θ vθ
  have low:=overall hc path bp F₁ F₂ (q₁ _ vθ) meas g ap m.cross.cap f.tiny l e₀
    (fun _ hy => Margins.cover u nodes g (signs _ vθ) p₀ hy)
  have hits:=selection u nodes g bp (signs _ vθ) p₀ low
  refine ⟨_,_,F₁.member _ (q₁ _ vθ),F₂.member _ q₀,md,carry hits ?_⟩
  intro r hr
  exact ((canonical hc md).spatial r hr _).mp ((res.spatial r hr _).mpr rfl)
#print axioms tuned

end Fine

end Optical.Taper
