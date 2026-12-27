import SmoothInstall
import TaperSet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.PolynomialArms
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R} {qs : List R} {E₀ : R → R}

/-- All rates outside the selected list have strictly larger mean. -/
def Exact (hc : CompleteUnit R) (b c L₁ L₂ K B : R) (qs : List R) :=
  ∃ w v : R → R, Bern.Polynomial w ∧ Bern.Polynomial v ∧ ∃ g : Medium flat w v b c L₁ L₂ K,
    (∀ x, Global (physicalMean g hc) x ↔ x∈qs) ∧
    ∀ r,0≤r → B≤b*physicalMean g hc r ∧ (B=b*physicalMean g hc r ↔ r∈qs)

theorem Realized.exactly (hc : CompleteUnit R)
    (j : Realized b c K L₁ L₂ B (Marks d t n τ)) (kp : 1≤K)
    (i : 0<b) (l : 0<c) (u : b+c=1)
    (a : ∃ x,x∈qs) (s : ∀ x,x∈qs → 0≤x)
    (w : ∀ r,r∈qs ↔ Marks d t n τ r) :
    Exact hc b c L₁ L₂ K B qs := by
  obtain ⟨v₁,v₂,s₁,s₂,a₁,a₂,M,r,h⟩:=j
  let g : Medium flat v₁ v₂ b c L₁ L₂ K :=
    ⟨⟨uniform R,s₁.speed,s₂.speed⟩,⟨fun _ _ => kp,s₁.upper,s₂.upper⟩,
      le_of_lt i,l,u,le_of_lt s₁.len,le_of_lt s₂.len⟩
  have q:=canonical hc g
  have z (x : R) (p : 0≤x) : Floor b B (physicalMean g hc) x (x∈qs) := by
    have e:=(q.spatial _ p _).mp (r x p)
    unfold Floor
    rw [←e,w x]
    exact h x p
  exact ⟨v₁,v₂,a₁,a₂,g,exactSet i a s z,z⟩

theorem select (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (kp : 1≤K) (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (dim : n=2*m) (pos : 1≤m)
    (low : 1≤H) (hi : H^3≤(n:R)) (span : E₀ (H/4)≤(n:R))
    (l₁ : E₀ (H/4)≤b⁻¹*L₁) (l₂ : E₀ (H/4)≤b⁻¹*L₂)
    (capacity : 10^76*(n:R)^4≤K*b^2*H^2) :
    ∃ x y B,0<x ∧ x<y ∧ 2≤10^44*(n:R)^3*(y-x) ∧
      B*H^2=64*10^68*(n:R)^4 ∧
      ∀ qs : List R,qs.length=m → (∀ r∈qs,x<r ∧ r<y) → Exact hc b c L₁ L₂ K B qs := by
  obtain ⟨s,D,d,t,h,B,L,g,q,j,_,v,_,_,l₀,v₀,a,_,_,_,_⟩:=
    Growth.plan exp (show 2≤n by omega) low hi span bp small capacity
  rw [←q] at l₁ l₂
  obtain ⟨x,y,δ,px,p,w,_,_,f⟩:=prescribeWide hc (le_of_lt g.dp) g.tiny g.tp dim pos
  refine ⟨x,y,B,px,p,?_,g.cost,?_⟩
  · have := mul_le_mul_of_nonneg_left w
      (mul_nonneg (show (0:R)≤10^44 by grind) (sq_nonneg (a:=(n:R))))
    have :=g.price
    grind (ematch := 0)
  intro qs len pts
  obtain ⟨τ,h₀,_,twice,e⟩:=f qs len pts
  have r:=install hc exp bp cp unit small g j v l₀ v₀ a l₁ l₂ h₀ twice
  have i : ∃ x,x∈qs := by
    cases qs with
    | nil => simp at len;omega
    | cons x l => exact ⟨x,by simp⟩
  exact r.exactly hc kp bp cp unit i (fun x u => le_of_lt (lt_trans px (pts x u).1)) e

#print axioms select

end Optical.Taper.PolynomialArms
