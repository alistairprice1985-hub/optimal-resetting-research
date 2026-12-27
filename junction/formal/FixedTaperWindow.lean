import FixedTaperScales

/-! On the compressed band the skew 1/x is small even in the norm
of all successive divided differences needed by cancellation. -/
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

namespace Setup
variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem compressed (one : H=1) (low : 10^14*e₀≤1) (price : 100*w=h) :
    3*d*D≤w := by
  have m :=u₀.growth.units
  rw [one] at m
  have n :=u₀.growth.scale
  have k :=congrArg (fun t => e₀*t) m
  dsimp only at k
  rw [u₀.freq,u₀.growth.cutoff]
  grind

theorem fine (one : H=1) (low : 10^14*e₀≤1) (price : 100*w=h)
    (rad : 0≤δ) (sm : 4*δ*(n:R)≤1) :
    Window (band d₀ n) δ n D d t w := by
  have j := u₀.shrink rad sm
  have k := u₀.compressed one low price
  have p := le_of_lt j.left
  have c := mul_le_mul_of_nonneg_left j.size p
  have r := j.hn
  have l := j.cap
  have dw : d*D≤1 := by grind
  have dd := mul_nonneg p (show 0≤D by have :=j.size;grind)
  have y := mul_le_mul_of_nonneg_left dw p
  have z := mul_le_mul_of_nonneg_right dw (show 0≤d*(d*D) from mul_nonneg p dd)
  refine ⟨sm,rad,j.width,j.left,j.tiny,j.price,by grind,by grind,j.size,?_,
    by grind,by grind,by grind,j.real,j.right,j.flip,j.ample⟩
  rw [u₀.growth.cutoff]
  have := u₀.growth.price
  have := u₀.growth.scale
  grind

theorem skewBook (one : H=1) (low : 10^14*e₀≤1) (price : 100*w=h)
    (rad : 0≤δ) (sm : 4*δ*(n:R)≤1) :
    Book (band d₀ n) δ n (skew d) w := by
  have j := u₀.shrink rad sm
  have k :=u₀.compressed one low price
  have f := (j.simple.2.mul j.divs.1).scale d
  rw [normPos (le_of_lt u₀.dp)] at f
  apply (f.mono (B:=w) (by grind)).congr
  intro y _
  unfold skew;grind

theorem budget : ∃ w, 0<w ∧ 100*w=h := by
  refine ⟨(100:R)⁻¹*h,mul_pos (inv_pos_iff.mpr (by grind)) u₀.growth.hp,?_⟩
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]

end Setup
end Optical.Taper.Fixed
