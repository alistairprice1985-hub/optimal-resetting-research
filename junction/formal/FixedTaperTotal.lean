import FixedTaperExterior

/-! Assemble the global comparison. Zero uses mass. The low end uses
both terminal loads, the intermediate band uses cancellation, and the
upper end uses the mixed path factor followed by the bare path. -/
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

variable {ε₀ : R} {G₀ : Join.Grid E₀ n (t*α) d s L ε}
variable (F₁ : ShortArm G₀ κ₁ X B K e₀ mode) (F₂ : LongArm G₀ κ₂ Y B K e₀ q mode)
variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem Setup.lowRate (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (hp : Deck (2*n) (64*(t*α)) p) (qg : 1≤2*g*q)
    (z : Receipt rev b c a g B C₀ S₀ Y₀ (F₁.Y p) (F₂.Y (fun _ => 0)) M₀)
    (hr : 0<r) (xr : 1<x) (eq : B*r=x^2-1) (w : e₀*x≤1) :
    B<b*a*g*M₀ r := by
  have q₀:=Deck.null (n:=2*n) (show 0≤64*(t*α) by have :=G₀.zp;grind)
  have j:=le_of_lt hr
  have u:=le_of_lt xr
  have e : r*B=x^2-1 := by grind
  have l:=F₁.low p hp x r u w j e
  obtain ⟨v,t₁⟩:=F₂.low _ q₀ x r u w j e
  obtain ⟨a₀,b₀,_,k,h⟩:=u₀.transfer path hr z
  have y : 1≤joint b c S₀ Y₀ r := by grind (ematch := 0)
  have i : 0<x^2-1 := by rw [←eq];exact mul_pos (lt_of_lt_of_le zero_lt_one u₀.base) hr
  have m:=lt_of_lt_of_le (low u₀.gp qg (le_trans zero_le_one a₀) b₀ y i
    (z.left _ j) (z.right _ j) l v t₁) h
  apply (mul_lt_mul_iff_of_pos_right hr).mp
  rw [eq];grind (ematch := 0)

theorem Setup.allRates (hc : CompleteUnit R)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (hp : Deck (2*n) (64*(t*α)) p)
    (i : 0<α) (j : α≤2) (fee : 2*ε≤t) (qg : 1≤2*g*q)
    (nodes : Nodes (band d n) δ τ n)
    (z : Receipt rev b c a g B C₀ S₀ Y₀ (F₁.Y p) (F₂.Y (fun _ => 0)) M₀)
    (main : ∀ y,band d₀ n y →
      Floor (b*a*g) B M₀ (rate t d y) (∃ i,i<n ∧ y=τ i)) :
    ∀ r,0≤r → Floor (b*a*g) B M₀ r (Marks d t n τ r) := by
  intro r hr
  have h₁ : B<b*a*g*M₀ r ∨ B≤b*a*g*M₀ r ∧ Marks d t n τ r := by
    by_cases f : r=0
    · rw [f];exact Or.inl z.origin
    have k : 0<r:=by grind
    have p₀:=lt_of_lt_of_le zero_lt_one u₀.base
    obtain ⟨x,y,o,eq,a₀⟩:=everyRate hc u₀.dp p₀ k u₀.energy
    by_cases m : L<x
    · exact Or.inl (u₀.largeRate path z k
        (tailLarge u₀.mult p₀ k eq u₀.large u₀.limit m))
    by_cases low : e₀*x≤1
    · exact Or.inl (u₀.lowRate F₁ F₂ path hp qg z k o.range eq low)
    by_cases h : 10000*(n:R)<d*x
    · exact Or.inl (u₀.highRate F₁.toEndArm F₂.toEndArm path hp i j fee z o
        k eq (by grind) (by grind) h)
    obtain ⟨k₀,r₀⟩:=main y (u₀.bandOut o (by grind) (by grind))
    rw [a₀]
    by_cases t₀ : B=b*a*g*M₀ (rate t d y)
    · obtain ⟨i₀,l₀,h₀⟩:=r₀.mp t₀
      exact Or.inr ⟨k₀,i₀,l₀,by rw [h₀]⟩
    exact Or.inl (by grind)
  have h₂ : Marks d t n τ r → B=b*a*g*M₀ r := by
    rintro ⟨i,l,rfl⟩
    exact (main _ ((u₀.nodes nodes).inside i l).1).2.mpr ⟨i,l,rfl⟩
  rcases h₁ with m|⟨m,l⟩
  · exact ⟨le_of_lt m,fun _ => by grind,h₂⟩
  exact ⟨m,fun _ => l,h₂⟩

#print axioms Setup.allRates
end Optical.Taper.Fixed
