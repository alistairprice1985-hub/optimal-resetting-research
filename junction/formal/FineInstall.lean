import FineTuned
import BoundarySelect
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

namespace Fine
variable {ε ρ σ ξ μ ν η κ ζ : R} {θ ξ₀ q₀ : Nat → R}

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar Box)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L (ε/2)}
variable {P₀ T₀ V₀ W₀ : R → Jet R}
variable {F₀ : Nat → Nat → R}
variable {mode : Boundary.Design R}

variable {L₁ L₂ : R}

theorem install (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (g : Growth n H s D d t h B) (cash : (b⁻¹)^2*(1024*B)≤K)
    (low : 4≤B*(E₀ (-2*s))^2)
    (l : 1≤L) (e₀ : 1+24*B^2/b≤L^2) (v : 10000*(n:R)≤d*L)
    (l₁ : E₀ (2*s)≤b⁻¹*L₁) (l₂ : E₀ (2*s)≤b⁻¹*L₂)
    (u : Budget n k σ) (nodes : Centres n k σ τ) (even : ∃ m,n=2*m) :
    ∀j : Boundary.Design R, Visible j hc b c L₁ L₂ K k (1+σ^13) := by
  obtain ⟨C,S,X,Y,P₀,T₀,V₀,W₀,path,id⟩:=regPath hc (uniform R) (le_of_lt bp) cp unit
  have w:=g.window (δ:=0) (le_refl _) (by grind)
  obtain ⟨P,s₀,V,A,α,m,a⟩:=align hc w path bp (fun _ _ => rfl)
  have j : 0<α:=by have :=m.pos;grind
  have z:=mul_pos g.tp j
  obtain ⟨ε,e,f⟩:=g.supply m.pos m.cross.cap
  obtain ⟨G⟩:=Join.grid hc exp (show 0<n by have :=g.dim;omega) z g.dp w.tiny g.sp l (show 0<ε/2 by have :=f.eps;grind) f.power
  have cc:=Field.mul_inv_cancel (show c≠0 by grind)
  have left : 1≤c⁻¹:=(mul_le_mul_iff_of_pos_left cp).mp (by grind)
  have right : c⁻¹≤2:=(mul_le_mul_iff_of_pos_left cp).mp (by grind)
  intro order
  obtain ⟨F₁⟩:=Boundary.mount G hc l (le_refl 1) (by grind) l₁ g.large.1 low cash bp (by grind) order
  obtain ⟨F₂⟩:=Boundary.mount G hc l left right l₂ g.large.1 low cash bp (by grind) order
  obtain ⟨F,h₀⟩:=rows u.positive nodes.arc
  obtain ⟨p,base₀⟩:=makeBase w m (g.patch (by
    unfold patch;rw [normPos (le_refl _)];grind)) g.dim even
  exact tuned hc bp cp unit path id m a w g f v F₁ F₂ u nodes h₀ base₀ l e₀

theorem available (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (dim : n=2*m) (pos : 1≤m)
    (low : 1≤H) (hi : H^3≤(n:R)) (span : E₀ (H/4)≤(n:R))
    (l₁ : E₀ (H/4)≤b⁻¹*L₁) (l₂ : E₀ (H/4)≤b⁻¹*L₂)
    (capacity : 10^76*(n:R)^4≤K*b^2*H^2)
    (u : Budget n k σ) (nodes : Centres n k σ τ) :
    ∀j : Boundary.Design R, Visible j hc b c L₁ L₂ K k (1+σ^13) := by
  obtain ⟨s,D,d,t,h,B,L,g,q,j,_,v,_,_,l₀,v₀,a,_,_,_,_⟩:=
    Growth.plan exp (show 2≤n by omega) low hi span bp small capacity
  rw [←q] at l₁ l₂
  exact install hc exp bp cp unit small g j v l₀ v₀ a l₁ l₂ u nodes ⟨m,dim⟩
#print axioms available

end Fine

end Optical.Taper
