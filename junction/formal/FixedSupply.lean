import FixedPlant
import FixedFrame
import FixedEndSetup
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

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}

/-- The interpolation step only needs a grid and two finite loads.
All material costs enter separately through EndProduction. -/
def Producer (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [Euclidean R] : Prop :=
  ∀ {E₀ : R → R} {rev : Bool} {n : Nat} {a g e₀ H s₀ D d₀ t h B₀ d s B L b c δ q : R}
    {J₀ : Kernel (1:R)} {Jc : Kernel c} {C₀ S₀ X₀ Y₀ : R → R → R}
    {P₀ T₀ V₀ W₀ : R → Jet R} {τ : Nat → R},
    CompleteUnit R → Switch.BM.Exponential E₀ →
    Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b →
    Path b c J₀ Jc C₀ S₀ X₀ Y₀ → (∀ x, Inside 1 x → J₀.w x=1) →
    Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀ →
    Nodes (band d n) δ τ n → Contact.Pairs τ n →
    0<q → 1≤2*g*q →
    ∃ z ε, ∃ G₀ : Join.Grid E₀ n z d s L ε, ε*2^(120*n)≤1 ∧ q*ε≤1 ∧
      ∀ {mode : Boundary.Design R} {κ₁ κ₂ X Y K : R},
        ∀ (A₁ : ShortArm G₀ κ₁ X B K e₀ mode) (A₂ : LongArm G₀ κ₂ Y B K e₀ q mode),
          ∃ p, Deck (2*n) (64*z) p ∧ ∀ M₀,
            Receipt rev b c a g B C₀ S₀ Y₀ (A₁.Y p) (A₂.Y (fun _ => 0)) M₀ →
            ∀ r, 0≤r → Floor (b*a*g) B M₀ r (Marks d t n τ r)

variable (p₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include p₀

theorem Setup.sizeData : 0<a ∧ 0<B ∧ 0<d ∧ 32*d≤1 ∧ 80≤B*d^2 ∧ 1≤e₀*L ∧ 2≤d*L := by
  have f:=p₀.freq
  have z:=p₀.growth
  have scale:=p₀.cost
  have i:=z.dp
  have e:=p₀.ep
  have j:=mul_le_mul_of_nonneg_right p₀.cap (le_of_lt i)
  have v:=z.tiny
  have h:=z.large.2.1
  have w:=z.bp
  have o:=z.big
  have l:=p₀.large
  have t:=p₀.cutoff
  have k:=mul_le_mul_of_nonneg_right v (le_of_lt (mul_pos e (show 0<L by grind)))
  have pk:0<B := (mul_lt_mul_iff_of_pos_right (DiskProof.square e)).mp (by grind)
  exact ⟨by have:=p₀.sum;have:=p₀.unit;grind,pk,by rw [f];exact mul_pos e i,
    by grind,by rw [f];rw [←scale] at h;grind,by rw [f] at t;grind,by grind⟩

theorem Setup.terminal (G : Join.Grid E₀ n z d s L ε)
    (scale : 1≤2*κ) (room : e₀≤128*(κ*X-(E₀ (2*s)-1)))
    (core : 128*(E₀ (2*s)-1)≤e₀ ∨ e₀=1) (floor : 16≤B*(E₀ (-2*s))^2)
    (tiny : ε*2^(120*n)≤1) : EndSetup G κ X B e₀ := by
  obtain ⟨_,_,_,a,b,c,d⟩:=p₀.sizeData
  exact ⟨p₀.ep,p₀.cap,scale,room,core,floor,p₀.span,a,b,c,d,tiny⟩

#print axioms Setup.sizeData
#print axioms Setup.terminal

end Optical.Taper.Fixed
