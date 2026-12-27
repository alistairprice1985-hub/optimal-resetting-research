import TaperBase
import FixContact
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

theorem excess (s : 0<y) (r : y≤2) (n : 0≤A) (z₀ : 0<z) (m : z≤2*X)
    (d₁ : y^2*x=y^2*a+A*X) :
    z*A≤8*(x-a) ∧ (A=0 → x=a) := by
  have e : y^2*(x-a)=A*X := by grind
  have k := mul_nonneg n (show 0≤X by grind)
  have p := mul_pos s s
  have u : 0<y^2 := by grind
  have b : 0≤x-a := (mul_le_mul_iff_of_pos_left u).mp (by grind)
  have v : y^2≤4 := by have :=mulWeak (le_of_lt s) (le_of_lt s) r r;grind
  constructor
  · have := mul_le_mul_of_nonneg_right v b
    have := mul_le_mul_of_nonneg_right m n
    grind
  intro j
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_left u).mp <;> grind

theorem slopes (k₀ : 2≤n) (l : ∀ y,S y → -1<y ∧ y<1)
    (a : Nodes S δ τ n) (pair : Contact.Pairs τ n)
    (h : Book S δ n f H) (s : 16*H≤1) (w : 0<z)
    (e : ∀ y,S y → (1-y)^2*g y=z*(1+y+f y)) :
    ∃ p,Deck (2*n) (32*z) p ∧
      ∀ y,S y → z*chain τ n y≤8*(g y-read p (2*n) y) ∧
        (chain τ n y=0 → g y=read p (2*n) y) := by
  obtain ⟨k,v,j⟩:=pair
  subst n
  have pr : Contact.Pairs τ (2*k) := ⟨k,rfl,j⟩
  obtain ⟨p,b,c,t⟩:=blueprint (by omega : 0<k)
    (fun y u => le_of_lt (l y u).2) a h s w
  refine ⟨p,⟨b,c⟩,?_⟩
  intro y r
  obtain ⟨X,i,j⟩:=t y r
  obtain ⟨o,r₁⟩:=l y r
  exact excess (by grind : 0<1-y) (by grind) (Contact.sign pr y).1 w i ((e y r).trans j)

end Optical.Taper
