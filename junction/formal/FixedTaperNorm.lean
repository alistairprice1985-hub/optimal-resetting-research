import FixedTaperData

/-! The weighted ideal polynomial divides by the harmless factor
1+(a-1)/x. The term with its active linear coefficient is then absorbed
into the mixed slope. Neither operation changes the leading coefficient. -/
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

def factor (a d y : R) := 1+(a-1)*skew d y
def inverse (a d y : R) := (factor a d y)⁻¹
def passage (d y : R) := skew d y*(1-skew d y)⁻¹
def offset (a g d : R) (P : R → R) (y : R) := a*g*(inverse a d y*P y)
def suffix (a g d : R) (V : R → R) (y : R) := g*(inverse a d y*V y)
def mixed (a d : R) (F A : R → R) (y : R) :=
  inverse a d y*(A y+a*(passage d y*F y))

theorem weightInv (x : Book S δ n (skew d) w) (v : 2*w≤1) (lo : 1≤a) (hi : a≤2) :
    Book S δ n (inverse a d) (1+2*w) ∧
    Book S δ n (fun y => inverse a d y-1) (2*w) ∧
    Book S δ n (passage d) (2*w) := by
  have i:=x.nn
  have z:=x.shrink i (by have :=mul_le_mul_of_nonneg_right hi i;grind) (show 0≤a-1 by grind)
  have j : Book S δ n (inverse a d) (1+2*w) := z.recip (by grind) (by
    have :=mul_le_mul_of_nonneg_left v i;grind)
  have k := j.mono (B:=2) (by grind)
  refine ⟨j,?_,?_⟩
  · apply (((k.mul z).scale (-1)).mono (B:=2*w) (by rw [minus,normPos zero_le_one];grind)).congr
    · intro y u
      have l := z.bound u
      have a₀ : 0<factor a d y := by unfold factor;grind
      have := Field.inv_mul_cancel (show factor a d y≠0 by grind)
      unfold inverse
      unfold factor at *
      grind
  have neg := x.scale (-1)
  rw [minus,normPos zero_le_one,Semiring.one_mul] at neg
  have h := neg.recip (B:=2) (by grind) (by grind)
  apply ((x.mul h).mono (B:=2*w) (by grind)).congr
  intro y _
  unfold passage
  rw [show 1+ -1*skew d y=1-skew d y by grind]

theorem mixedBound (x : Book S δ n (skew d) w) (v : 100000000*h≤1)
    (lo : 1≤a) (hi : a≤2) (price : 100*w=h)
    (k : Shift S δ n A₀ α w) (j : Book S δ n F 6) :
    Shift S δ n (mixed a d F A₀) α h := by
  have z := x.nn
  have i := k.nn
  have c := k.cap
  obtain ⟨b,e,t⟩:=weightInv x (by grind) lo hi
  have r := b.mono (B:=2) (by grind)
  have s := k.close
  have u := e.shrink (show 0≤4*w by grind) (by
    have := mul_le_mul_of_nonneg_right c z;grind) i
  have f := (t.mul j).shrink (show 0≤24*w by grind) (by
    have := mul_le_mul_of_nonneg_right hi z;grind) (show 0≤a by grind)
  have cl : Book S δ n (fun y=>mixed a d F A₀ y-α) (8*h) := by
    apply ((((r.mul s).add u).add (r.mul f)).mono (B:=8*h) (by grind)).congr
    intro y _
    unfold mixed;grind
  have m : Book S δ n (fun _ => α) 2 := Book.const (by rw [normPos i];exact c)
  exact ⟨i,c,((cl.add m).mono (B:=6) (by grind)).congr (by intro y _;grind),cl⟩

end Optical.Taper.Fixed
