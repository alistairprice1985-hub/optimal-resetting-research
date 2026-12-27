import TaperField
import TaperTilt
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

variable {P s₀ V A₀ : R → R}
def denom (t d : R) (s a : R → R) (y : R) :=
  rate t d y*a y + skew d y*rate t d y*(s y-a y)
def numer (d b : R) (P s v a : R → R) (y : R) :=
  b*P y*(eta d y+theta d y)+(plusY y-eta d y)*a y+
    (d*lessY y-theta d y)*(s y+v y-a y)
def defect (d b α t : R) (P s v a : R → R) (y : R) :=
  numer d b P s v a y - α*plusY y*(1+denom t d s a y)

namespace FieldData
variable (m₀ : FieldData S δ n P s₀ V A₀ b α h) (w₀ : Window S δ n D d t h)
include m₀ w₀

theorem mainDenom : Book S δ n (denom t d s₀ A₀) (14*h) := by
  have i:=m₀.cross.slope
  exact ((w₀.rateBound.mul i).add (w₀.tilted.mul (m₀.middle.sub i))).mono (by grind)

theorem little : Book S δ n (defect d b α t P s₀ V A₀) (700*h) := by
  obtain ⟨p,q,v⟩:=w₀.caps
  have a:=m₀.cross.slope
  have r:=w₀.simple.1
  have k₁:=((m₀.offset.scale b).mul (p.add q))
  rw [normPos (le_of_lt m₀.bp)] at k₁
  have k₂:=(r.mul m₀.cross.close).sub (p.mul a)
  have k₃:=(v.sub q).mul ((m₀.middle.add m₀.suffix).sub a)
  have k₄:=(r.scale α).mul (m₀.mainDenom w₀)
  rw [normPos m₀.cross.nn] at k₄
  have z := (((k₁.add k₂).add k₃).sub k₄)
  have := mul_le_mul_of_nonneg_right m₀.small (le_of_lt w₀.hn)
  have := mul_le_mul_of_nonneg_right m₀.cross.cap (le_of_lt w₀.hn)
  have := w₀.hn
  apply (z.mono (B:=700*h) (by grind)).congr
  intro y _
  unfold defect numer;grind

theorem normalized : ∃ f, Book S δ n f (16800*h) ∧
    ∀ y,S y → numer d b P s₀ V A₀ y=
      α*(plusY y+f y)*(1+denom t d s₀ A₀ y) := by
  have c:=w₀.cap
  have p:=m₀.pos
  have a : 0<α := by grind
  have w:=Field.mul_inv_cancel (show α≠0 by grind)
  have i:=(m₀.mainDenom w₀).recip (B:=2) (by grind) (by grind)
  have j:=((m₀.little w₀).mul i).scale α⁻¹
  rw [normPos (le_of_lt (inv_pos_iff.mpr a))] at j
  have z : α⁻¹≤12 := (mul_le_mul_iff_of_pos_left a).mp (by grind)
  refine ⟨_,j.mono (by have := mul_le_mul_of_nonneg_right z (le_of_lt w₀.hn);grind),?_⟩
  intro y hy
  have :=(m₀.mainDenom w₀).bound hy
  have := Field.mul_inv_cancel (show 1+denom t d s₀ A₀ y≠0 by grind)
  unfold defect;grind
end FieldData

end Optical.Taper
