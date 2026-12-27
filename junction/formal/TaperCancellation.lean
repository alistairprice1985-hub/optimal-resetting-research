import TaperSlope
import TaperIdeal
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

def patch (y : R) := 4*norm y≤1
variable {P s₀ V A₀ : R → R}
variable {φ : (Nat → R) → R → R}

structure SmallMap (S : R → Prop) (δ : R) (n : Nat) (z e : R)
    (φ : (Nat → R) → R → R) : Prop where
  small : 48*e*(8:R)^n≤z
  cont : Pointwise (2*n) (Deck (2*n) (64*z)) patch φ
  core : ∀ U, Deck (2*n) (64*z) U → Book patch δ (n+1) (φ U) e
  outer : ∀ U, Deck (2*n) (64*z) U → ∀ y,S y → ¬patch y → -e≤φ U y

theorem patchNodes (n₀ : 2≤n) (a : Nodes S δ τ n) :
    Nodes patch δ τ n := by
  refine ⟨a.left,a.small,?_⟩
  intro i l
  have t:= (a.inside _ l).2
  have c : (1:R)≤(n:R) := by
    cases n with
    | zero => omega
    | succ n => rw [Semiring.natCast_succ]; have :=cast_nn (R:=R) n;grind
  have := mul_le_mul_of_nonneg_left c a.left
  have :=a.small
  exact ⟨by unfold patch;grind,t⟩


theorem FieldData.cancel (m₀ : FieldData S δ n P s₀ V A₀ b α h)
    (w₀ : Window S δ n D d t h) (hc : CompleteUnit R)
    (hn : 2≤n) (nodes : Nodes S δ τ n) (pair : Contact.Pairs τ n)
    (small : SmallMap S δ n (t*α) e φ) :
    ∃ U, Deck (2*n) (64*(t*α)) U ∧
      ∀ y,S y →
        let X := ideal d b t P s₀ V A₀ y+φ U y+read U (2*n) y
        t*α*chain τ n y≤16*X ∧ 0≤X ∧
        (X=0 ↔ ∃ i,i<n ∧ y=τ i) := by
  obtain ⟨f,g,r⟩:=m₀.normalized w₀
  have w:=mul_pos w₀.price (show 0<α by have :=m₀.pos;grind)
  have j (y : R) (s : S y) : -1<y ∧ y<1 := ⟨(w₀.real _ s).1,(w₀.real _ s).2.1⟩
  have m (y : R) (s : S y) : norm y≤1 := normOf (le_of_lt (j y s).1) (le_of_lt (j y s).2)
  obtain ⟨p,base,a⟩:=slopes hn j nodes pair g (by have :=w₀.cap;grind)
    w (g:=ideal d b t P s₀ V A₀) (fun y s => m₀.divideMain w₀ s (r y s))
  obtain ⟨U,b,_,h⟩:=Contact.exactList hc hn (fun _ j => j) (patchNodes hn nodes) pair
    w base small.small small.cont small.core small.outer m
    (f:=ideal d b t P s₀ V A₀) (fun y s => (a y s).1) (fun y s => (a y s).2)
  exact ⟨U,b,h⟩

#print axioms FieldData.cancel

end Optical.Taper
