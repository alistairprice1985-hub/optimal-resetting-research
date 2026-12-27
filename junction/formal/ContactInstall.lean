import ContactMiddle
import BoundaryTotal
import TaperSetup
import TaperInstall
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Boundary
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {mode : Optical.Taper.Boundary.Design R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R} {ε : R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

variable {L₁ L₂ : R}
open PolynomialArms (Deep)

def RealizedSharp (j : Design R) (b c K L₁ L₂ B : R) (d t : R) (n : Nat) (τ : Nat → R) :=
  ∃ w v : R → R,Segment w L₁ K ∧ Segment v L₂ K ∧
    j.accepts w ∧ j.accepts v ∧ ∃ M : R → R,
    (∀ r,0≤r → Mean flat w v b c L₁ L₂ r (M r)) ∧
    (∀ r,0≤r → Floor b B M r (Marks d t n τ r)) ∧ Sharp b B d t n τ M


theorem installSharp (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (g : Growth n H s D d t h B) (cash : (b⁻¹)^2*(1024*B)≤K)
    (low : 4≤B*(E₀ (-2*s))^2)
    (l : 1≤L) (e₀ : 1+24*B^2/b≤L^2) (v : 10000*(n:R)≤d*L)
    (l₁ : E₀ (2*s)≤b⁻¹*L₁) (l₂ : E₀ (2*s)≤b⁻¹*L₂)
    (nodes : Nodes (band d n) δ τ n) (twice : Contact.Pairs τ n) :
    ∀j : Design R, RealizedSharp j b c K L₁ L₂ B d t n τ := by
  obtain ⟨C,S,X,Y,P₀,T₀,V₀,W₀,path,id⟩:=regPath hc (uniform R) (le_of_lt bp) cp unit
  have w:=g.window nodes.left nodes.small
  obtain ⟨P,s₀,V,A,α,m,a⟩:=align hc w path bp (fun _ _ => rfl)
  have j : 0<α:=by have :=m.pos;grind
  have z:=mul_pos g.tp j
  obtain ⟨ε,e,f⟩:=g.supply m.pos m.cross.cap
  obtain ⟨G⟩:=Join.grid hc exp (show 0<n by have :=g.dim;omega) z g.dp w.tiny g.sp l (show 0<ε/2 by have :=f.eps;grind) f.power
  have cc:=Field.mul_inv_cancel (show c≠0 by grind)
  have left : 1≤c⁻¹:=(mul_le_mul_iff_of_pos_left cp).mp (by grind)
  have right : c⁻¹≤2:=(mul_le_mul_iff_of_pos_left cp).mp (by grind)
  intro order
  obtain ⟨F₁⟩:=mount G hc l (le_refl 1) (by grind) l₁ g.large.1 low cash bp (by grind) order
  obtain ⟨F₂⟩:=mount G hc l left right l₂ g.large.1 low cash bp (by grind) order
  obtain ⟨p,q,main⟩:=realizeSharp hc path (fun _ _ => le_refl _) id m a g f v F₁ F₂ nodes twice
  have q₀:=Deck.null (n:=2*n) (show 0≤64*(t*α) by grind)
  obtain ⟨M,defn,meas⟩:=measured (H₁:=F₁.Y p)
    (H₂:=fun r => c*F₂.Y (fun _ => 0) r) hc bp cp unit path id
    (F₁.seg p q) (F₂.seg _ q₀) (F₁.solver p q) (F₂.solver _ q₀) (F₁.mass q)
    (fun r _ => by rw [F₁.Yeq q];grind)
    (fun r _ => by dsimp only;rw [F₂.Yeq q₀];grind)
  exact ⟨_,_,F₁.seg p q,F₂.seg _ q₀,F₁.member p q,F₂.member _ q₀,M,defn,fullCurve hc path bp F₁ F₂ q meas g j m.cross.cap f.tiny l e₀
    nodes (main _ meas).1,(main _ meas).2⟩

#print axioms installSharp
end Optical.Taper.Boundary

