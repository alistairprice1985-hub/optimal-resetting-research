import ContactTrace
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

variable {qs : List R} {P s₀ V A₀ : R → R} {φ : (Nat → R) → R → R}

theorem orderSlopes (k₀ : 2≤n) (l : ∀ y,S y → -1<y ∧ y<1)
    (a : Nodes S δ τ n) (pair : Contact.Pairs τ n)
    (h : Book S δ n f H) (s : 16*H≤1) (w : 0<z)
    (e : ∀ y,S y → (1-y)^2*g y=z*(1+y+f y)) :
    ∃ p,Deck (2*n) (32*z) p ∧
      ∀ y,S y → z*chain τ n y≤8*(g y-read p (2*n) y) ∧
        (chain τ n y=0 → g y=read p (2*n) y) ∧
        (patch y → g y-read p (2*n) y≤chain τ n y*(z*(12+32*(n:R)))) := by
  obtain ⟨k,v,j⟩:=pair
  subst n
  have pr : Contact.Pairs τ (2*k) := ⟨k,rfl,j⟩
  obtain ⟨p,b,c,t⟩:=orderBlueprint (by omega : 0<k)
    (fun y u => le_of_lt (l y u).2) a h s w
  refine ⟨p,⟨b,c⟩,?_⟩
  intro y r
  obtain ⟨X,i,v₀,j⟩:=t y r
  obtain ⟨o,r₁⟩:=l y r
  have r₀:= excess (by grind : 0<1-y) (by grind) (Contact.sign pr y).1 w i ((e y r).trans j)
  refine ⟨r₀.1,r₀.2,?_⟩
  intro i
  unfold patch at i
  have z₀:=normSides y
  have p₀:=sq_nonneg (a:=y)
  have q:=mul_le_mul_of_nonneg_left (v₀ (le_of_lt o)) (Contact.sign pr y).1
  have a₁:=mul_nonneg (le_of_lt w) (Contact.sign pr y).1
  have b₁:=mul_le_mul_of_nonneg_right (show 1≤2*(1-y)^2 by grind)
    (show 0≤g y-read p (2*(2*k)) y by have :=r₀.1;grind)
  have :=(e y r).trans j
  grind (ematch := 0)

#print axioms orderSlopes

end Optical.Taper
