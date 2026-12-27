import ContactSlopes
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

namespace Contact
variable {T : R → Prop}

theorem orderList (hc : CompleteUnit R) (hn : 2≤n)
    (s : ∀ x, 4*norm x≤1 → S x) (nodes : Nodes S δ τ n) (pair : Pairs τ n)
    (zp : 0<z) (base : Deck (2*n) (32*z) p) (small : 48*e*(8:R)^n≤z)
    (ct : Pointwise (2*n) (Deck (2*n) (64*z)) S φ)
    (bk : ∀ U, Deck (2*n) (64*z) U → Book S δ (n+1) (φ U) e)
    (tail : ∀ U, Deck (2*n) (64*z) U → ∀ y, T y → ¬S y → -e≤φ U y)
    (range : ∀ y, T y → norm y≤1)
    (ideal : ∀ y, T y → z*chain τ n y≤8*(f y-read p (2*n) y))
    (zero : ∀ y, T y → chain τ n y=0 → f y=read p (2*n) y)
    (cap : ∀ y, T y → S y → f y-read p (2*n) y≤chain τ n y*(z*(12+32*(n:R)))) :
    ∃ U, Deck (2*n) (64*z) U ∧ cost (fun i => U i+p i) (2*n)≤2*e ∧
      ∀ y, T y → z*chain τ n y≤16*(f y+φ U y+read U (2*n) y) ∧
        0≤f y+φ U y+read U (2*n) y ∧
        (f y+φ U y+read U (2*n) y=0 ↔ ∃ i, i<n ∧ y=τ i) ∧
        (S y → f y+φ U y+read U (2*n) y≤chain τ n y*(z*(13+32*(n:R)))) := by
  have d : Deck (2*n) (64*z) p := ⟨base.1,base.2.loose (by grind)⟩
  obtain ⟨U,u,_,c,w,ρ,b,q⟩ := balance hc hn s nodes zp base
    (budget small (bk p d).nn).2 ct bk
  refine ⟨U,u,c,?_⟩
  intro y l
  have g := preserve hn nodes pair zp small s (ideal y l)
    (fun r => by rw [zero y l r]; grind (ematch := 0)) (w y (range y l))
    (fun a => ⟨ρ y,b.val a,q y a⟩) (tail U u y l)
  rw [readAdd,
    show f y-read p (2*n) y+φ U y+(read U (2*n) y+read p (2*n) y)=
      f y+φ U y+read U (2*n) y by grind (ematch := 0)] at g
  refine ⟨g.1,g.2.1,g.2.2,?_⟩
  intro hy
  have d:=q y hy
  rw [readAdd] at d
  have v:=cap y l hy
  have j:=le_trans (b.bound hy).2 (budget small b.nn).2
  have :=mul_le_mul_of_nonneg_left j (sign pair y).1
  grind (ematch := 0)


end Contact

theorem FieldData.contactCancel (m₀ : FieldData S δ n P s₀ V A₀ b α h)
    (w₀ : Window S δ n D d t h) (hc : CompleteUnit R)
    (hn : 2≤n) (nodes : Nodes S δ τ n) (pair : Contact.Pairs τ n)
    (small : SmallMap S δ n (t*α) e φ) :
    ∃ U, Deck (2*n) (64*(t*α)) U ∧
      ∀ y,S y →
        let X := ideal d b t P s₀ V A₀ y+φ U y+read U (2*n) y
        t*α*chain τ n y≤16*X ∧ 0≤X ∧
        (X=0 ↔ ∃ i,i<n ∧ y=τ i) ∧
        (patch y → X≤chain τ n y*(t*α*(13+32*(n:R)))) := by
  obtain ⟨f,g,r⟩:=m₀.normalized w₀
  have w:=mul_pos w₀.price (show 0<α by have :=m₀.pos;grind)
  have j (y : R) (s : S y) : -1<y ∧ y<1 := ⟨(w₀.real _ s).1,(w₀.real _ s).2.1⟩
  have m (y : R) (s : S y) : norm y≤1 := normOf (le_of_lt (j y s).1) (le_of_lt (j y s).2)
  obtain ⟨p,base,a⟩:=orderSlopes hn j nodes pair g (by have :=w₀.cap;grind)
    w (g:=ideal d b t P s₀ V A₀) (fun y s => m₀.divideMain w₀ s (r y s))
  obtain ⟨U,b,_,h⟩:=Contact.orderList hc hn (fun _ j => j) (patchNodes hn nodes) pair
    w base small.small small.cont small.core small.outer m
    (f:=ideal d b t P s₀ V A₀) (fun y s => (a y s).1) (fun y s => (a y s).2.1) (fun y s => (a y s).2.2)
  exact ⟨U,b,h⟩


#print axioms FieldData.contactCancel

end Optical.Taper
