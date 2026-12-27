import FixedTaperWindow
import FixedTaperNorm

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

theorem agSmall (sum : a+g=2) (v : 2*g≤1) : 4*(a*g)≤3 := by
  have p := mul_nonneg (show 0≤1-2*g by grind) (show 0≤3-2*g by grind)
  rw [show a=2-g by grind]
  grind

theorem weighted (x : Book S δ n (skew d) w)
    (cap : 100000000*h≤1) (price : 100*w=h)
    (sum : a+g=2) (gp : 0<g) (v : 2*g≤1)
    (bp : 0<b) (bc : b≤1)
    (j : Book S δ n P 2) (l : Book S δ n F 6) (k : Book S δ n V 6)
    (u : Shift S δ n A₀ α w) (i : 1≤12*α) :
    FieldData S δ n (offset a g d P) (fun _ => 0) (suffix a g d V) (mixed a d F A₀) b α h := by
  have z:=x.nn
  have lo : 1≤a := by grind
  have hi : a≤2 := by grind
  have inv := (weightInv x (by grind) lo hi).1
  refine ⟨bp,bc,?_,(bookZero n).mono (by grind),?_,mixedBound x cap lo hi price u l,i⟩
  · exact (inv.mul j).shrink (by grind) (by
      have y := agSmall sum v
      have := mul_le_mul_of_nonneg_left y z
      grind) (mul_nonneg (show 0≤a by grind) (le_of_lt gp))
  exact (inv.mul k).shrink (by grind) (by
    have :=mul_le_mul_of_nonneg_left v z;grind) (le_of_lt gp)

theorem firstBook (r : Bool) (j : Book S δ n F 2) (k : Book S δ n V 6) :
    Book S δ n (fun y=>first r (F y) (V y)) 6 ∧
    Book S δ n (fun y=>last r (F y) (V y)) 6 := by
  cases r
  · exact ⟨j.mono (by grind),k⟩
  exact ⟨k,j.mono (by grind)⟩

end Optical.Taper.Fixed
