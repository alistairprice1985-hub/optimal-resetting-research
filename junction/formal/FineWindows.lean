import FineRise
import PlaceBand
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

theorem Arc.window (u : Budget n k σ) (v : Arc (n:R) a) (q₁ : 32*d≤1)
    (l : a-σ≤y) (r : y≤a+σ) : band d n y := by
  have z:=v.lo
  have o:=v.weight
  have :=u.tiny
  have :=u.sn
  have :=mul_le_mul_of_nonneg_left r (cast_nn (R:=R) n)
  have e : (1:R)≤2*(n:R)*(1-y) := by grind
  have i : y<1 := by
    by_cases i : y<1
    · exact i
    have :=mul_nonneg (cast_nn (R:=R) n) (show 0≤y-1 by grind)
    grind
  have :=mul_le_mul_of_nonneg_right q₁ (show 0≤1-y by grind)
  unfold band lessY plusY
  grind

theorem Centres.free (u : Budget n k σ) (a : Centres n k σ τ) (v : i<k)
    (l : τ i-σ≤y) (r : y≤τ i+σ) (off : θ i=0) :
    Clear τ k σ θ y := by
  intro j w
  by_cases eq : i=j
  · subst j;exact Or.inl off
  right
  have :=normSides (y-τ j)
  have :=u.pos
  by_cases e : i<j
  · have :=a.sep i j e w;grind
  have :=a.sep j i (by omega) v;grind

theorem Centres.edge (u : Budget n k σ) (a : Centres n k σ τ) (v : i<k) (θ : Nat → R) :
    Clear τ k σ θ (τ i+σ) := by
  intro j w
  right
  have :=normSides (τ i+σ-τ j)
  have :=u.pos
  by_cases eq : i=j
  · subst j;grind
  by_cases e : i<j
  · have :=a.sep i j e w;grind
  have :=a.sep j i (by omega) v;grind

theorem rateWeak (p : 0<t) (d : R) (l : -1<x) (j : x≤y) (h : y<1) :
    rate t d x≤rate t d y := by
  by_cases u : x=y
  · subst y;exact le_refl _
  exact le_of_lt (rateStrict p d l (by grind) h)

theorem rateClosed (hc : CompleteUnit R) (p : 0<t) (l : -1<x) (h : y<1) (ord : x≤y)
    (q₁ : 0<r) (a : rate t d x≤r) (b : r≤rate t d y) :
    ∃ z,x≤z ∧ z≤y ∧ rate t d z=r := by
  obtain ⟨z,e,f,g⟩ := rateInverse hc p d q₁
  refine ⟨z,?_,?_,g⟩
  · by_cases i : z<x
    · have m : x<1 := by grind
      have :=rateStrict p d e i m;grind
    grind
  by_cases i : y<z
  · have :=rateStrict p d (show -1<y by grind) i f;grind
  grind
#print axioms Arc.window
#print axioms Centres.edge
#print axioms rateClosed

end Fine

end Optical.Taper
