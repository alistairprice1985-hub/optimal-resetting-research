import FixedReverse
import TaperSelect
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

/-- A finite, oriented Y with the assigned density constraint on both
reflectors and a common global lower bound attained precisely at the marks. -/
def Planted (mode : Boundary.Design R) (b c L₁ L₂ K Z B d t : R)
    (n : Nat) (τ : Nat → R) :=
  ∃ w v : R → R, Segment w L₁ K ∧ Segment v L₂ K ∧
    mode.accepts w ∧ mode.accepts v ∧ ∃ M : R → R,
    (∀ r,0≤r → Mean flat w v b c L₁ L₂ r (M r)) ∧
    (∀ r,0≤r → Floor Z B M r (Marks d t n τ r))

theorem plant (hc : CompleteUnit R) (hb : 0<b) (hl : 0<c) (unit : b+c=1)
    (path : Path b c (kernel hc (uniform R))
      (kernel hc (regSuffix (uniform R) (le_of_lt hb) unit)) C₀ S₀ X₀ Y₀)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (A : ShortArm G₀ κ₁ (first rev L₁ L₂) B K e₀ mode)
    (T : LongArm G₀ κ₂ (last rev L₁ L₂) B K e₀ q mode)
    (ap : 0<a) (gp : 0<g) (bp : 0<B) (qp : 0<q) (qg : 1≤2*g*q)
    (u : first rev b (b*c)*g*κ₁=1) (v : last rev b (b*c)*a*κ₂=1)
    (p₀ : Deck (2*n) (64*z) p)
    (finish : ∀ M, Receipt rev b c a g B C₀ S₀ Y₀ (A.Y p) (T.Y (fun _ => 0)) M →
      ∀ r,0≤r → Floor (b*a*g) B M r (Marks d t n τ r)) :
    Planted mode b c L₁ L₂ K (b*a*g) B d t n τ := by
  have q₀:=Deck.null (n:=2*n) (show 0≤64*z by have:=G₀.zp;grind)
  cases rev
  · obtain ⟨M,f,y⟩:=readout hc hb hl unit path id A T p₀ q₀ ap gp bp qp qg u v
    exact ⟨_,_,A.seg _ p₀,T.seg _ q₀,A.member _ p₀,T.member _ q₀,M,f,finish M y⟩
  obtain ⟨M,f,y⟩:=readReverse hc hb hl unit path id A T p₀ q₀ ap gp bp qp qg u v
  exact ⟨_,_,T.seg _ q₀,A.seg _ p₀,T.member _ q₀,A.member _ p₀,M,f,finish M y⟩

#print axioms plant

end Optical.Taper.Fixed
