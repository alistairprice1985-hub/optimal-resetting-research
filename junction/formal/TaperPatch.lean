import TaperCorr
import Lens
import Growth
import FixBlueprint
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

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R} {ε : R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L ε}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

theorem scaleEq (i : 0<b) (j : 0<c) (hv : c*v=x) (ha : b*c*a=y) :
    c⁻¹*x=v ∧ b⁻¹*c⁻¹*y=a := by
  obtain ⟨h,k⟩ := And.intro (Field.inv_mul_cancel (show c≠0 by grind))
    (Field.inv_mul_cancel (show b≠0 by grind))
  rw [←hv,←ha,←Semiring.mul_assoc,h,Semiring.one_mul,
    show b⁻¹*c⁻¹*(b*c*a)=(b⁻¹*b)*((c⁻¹*c)*a) by grind,h,k,Semiring.one_mul,Semiring.one_mul]
  exact ⟨rfl,rfl⟩

theorem tableEq (i : 0<b) (j : 0<c) (hr : 0≤r)
    (q : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀) :
    (T₀ r).v=S₀ r 1 ∧ c⁻¹*(V₀ r).v=vertical b c C₀ Y₀ r ∧
    b⁻¹*c⁻¹*(W₀ r).v=joint b c S₀ Y₀ r := by
  obtain ⟨_,a,v,w⟩:=q.identify r hr
  refine ⟨a.symm,?_⟩
  rw [v,w]
  exact scaleEq i j (verticalEq j b r C₀ Y₀) (jointEq j i r S₀ Y₀)

theorem patchBook (hc : CompleteUnit R) (i : 0<b)
    (h₁ : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (u : ∀ x,Inside 1 x → J₀.w x≤1)
    (m₀ : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (F₁ : Join.Family G₀ 1 X B K) (F₂ : Join.Family G₀ c⁻¹ Y B K)
    (g : Growth n H s D d t h B) (f : Supply n s d t α ε e)
    (v : 2≤d*L) (a : 8*δ≤1) (q : Deck (2*n) (64*(t*α)) p) :
    Book patch δ (n+1)
      (adjust b c d t n C₀ S₀ Y₀ F₁.Y (fun r => c*F₂.Y (fun _ => 0) r) p) e := by
  have cd := Field.mul_inv_cancel (show c≠0 by have :=h₁.last;grind)
  obtain ⟨F,w,eq⟩:=Lens.disk hc i h₁ u m₀ F₁ F₂ cd g.tiny g.large.1
    g.large.2.1 v f.lens f.grid q
  have k := GrowthPower.two (R:=R) (100*n)
  have l := Field.inv_mul_cancel (show (2:R)^(100*n)≠0 by grind)
  have r := Correction.estimate (F:=F) (n:=n+1) hc a (fun z vz => (w z vz).1 _)
    (fun z vz => (mul_le_mul_iff_of_pos_right k).mp
      (by rw [l];exact (w z vz).2))
    (f.disk (((2:R)^(100*n))⁻¹) (by rw [l];exact le_refl _))
  apply r.congr
  intro y hy
  have w₀:=insideAxis g.dp (g.patch hy)
  have rate₀:=le_of_lt (w₀.positive g.energy g.bp)
  have hz:=eq y _ _ hy w₀.split (w₀.eq g.energy) rate₀
  obtain ⟨j,l,k⟩:=tableEq i h₁.last rate₀ m₀
  rw [hz,realRe,j,l,k]
  rfl

#print axioms patchBook

end Optical.Taper
