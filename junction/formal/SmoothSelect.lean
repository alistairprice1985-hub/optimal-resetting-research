import DepthValue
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

def ExactDeep (hc : CompleteUnit R) (b c L₁ L₂ K B t x y : R) (qs : List R) :=
  ∃ w v : R → R, Bern.Polynomial w ∧ Bern.Polynomial v ∧ ∃ g : Medium flat w v b c L₁ L₂ K,
    (∀ r, Global (physicalMean g hc) r ↔ r∈qs) ∧
    (∀ r,0≤r → B≤b*physicalMean g hc r ∧ (B=b*physicalMean g hc r ↔ r∈qs)) ∧
    Depth.Control b B t x y qs (physicalMean g hc)

theorem Realized.exactly (hc : CompleteUnit R)
    (j : Realized b c K L₁ L₂ B d t n τ) (kp : 1≤K)
    (i : 0<b) (l : 0<c) (u : b+c=1)
    (a : ∃ x,x∈qs) (s : ∀ x,x∈qs → 0≤x)
    (w : ∀ r,r∈qs ↔ Marks d t n τ r)
    (ot : 0<t) (dp : 0<d) (oB : 0<B) (tiny : 32*d≤1)
    (dim : 2≤(n:R)) (size : n=2*qs.length)
    (hd : 0<δ) (node : Nodes (band d n) δ τ n) (pairs : PairedList (rate t d) qs τ) :
    ExactDeep hc b c L₁ L₂ K B t (rate t d (-δ)) (rate t d δ) qs := by
  obtain ⟨v₁,v₂,s₁,s₂,a₁,a₂,M,r,h,bonus⟩:=j
  let g : Medium flat v₁ v₂ b c L₁ L₂ K :=
    ⟨⟨uniform R,s₁.speed,s₂.speed⟩,⟨fun _ _ => kp,s₁.upper,s₂.upper⟩,
      le_of_lt i,l,u,le_of_lt s₁.len,le_of_lt s₂.len⟩
  have q:=canonical hc g
  have z (x : R) (p : 0≤x) : Floor b B (physicalMean g hc) x (x∈qs) := by
    have e:=(q.spatial _ p _).mp (r x p)
    unfold Floor
    rw [←e,w x]
    exact h x p
  refine ⟨v₁,v₂,a₁,a₂,g,exactSet i a s z,z,?_⟩
  intro v v₁ v₂
  obtain ⟨y,b₀,j₀,rfl⟩:=inBand hc (by grind : 1≤(n:R)) (le_of_lt dp) tiny ot hd node.small v₁ v₂
  have step : patch y:=by
    have :=mul_le_mul_of_nonneg_left dim node.left
    have :=node.small
    unfold patch;grind (ematch := 0)
  have e:=(q.spatial _ (le_of_lt (bandRate (le_of_lt dp) ot b₀)) _).mp
    (r _ (le_of_lt (bandRate (le_of_lt dp) ot b₀)))
  rw [←e]
  exact Depth.value ot oB step pairs node size dim (bonus y b₀ step)

theorem selectDeep (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (kp : 1≤K) (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (dim : n=2*m) (pos : 1≤m)
    (low : 1≤H) (hi : H^3≤(n:R)) (span : E₀ (H/4)≤(n:R))
    (l₁ : E₀ (H/4)≤b⁻¹*L₁) (l₂ : E₀ (H/4)≤b⁻¹*L₂)
    (capacity : 10^76*(n:R)^4≤K*b^2*H^2) :
    ∃ x y B t,0<x ∧ x<y ∧ 2≤10^44*(n:R)^3*(y-x) ∧
      B*H^2=64*10^68*(n:R)^4 ∧ 0<t ∧ 0<B ∧ 10^44*t*(n:R)^2=1 ∧ 2*t≤(n:R)*(y-x) ∧
      ∀ qs : List R,qs.length=m → (∀ r∈qs,x<r ∧ r<y) → ExactDeep hc b c L₁ L₂ K B t x y qs := by
  obtain ⟨s,D,d,t,h,B,L,g,q,j,_,v,_,_,l₀,v₀,a,_,_,_,_⟩:=
    Growth.plan exp (show 2≤n by omega) low hi span bp small capacity
  rw [←q] at l₁ l₂
  obtain ⟨δ,hd,hd'⟩:=nodeRadius (by have :=g.big;grind : 1≤(n:R))
  have h : 4*δ*(n:R)≤1:=by rw [hd'];exact le_refl _
  have w:=placeWidth g.tp (by have :=g.big;grind : 1≤(n:R)) hd hd' d
  obtain ⟨px,p₀,p₁⟩:=bandInterval (by have :=g.big;grind : 1≤(n:R)) (le_of_lt g.dp) g.tiny g.tp hd h
  refine ⟨_,_,B,t,px,lt_trans p₀ p₁,?_,g.cost,g.tp,g.bp,g.price,w,?_⟩
  · have := mul_le_mul_of_nonneg_left w
      (mul_nonneg (show (0:R)≤10^44 by grind) (sq_nonneg (a:=(n:R))))
    have :=g.price
    grind (ematch := 0)
  intro qs len pts
  obtain ⟨τ,h₀,pe,twice,e⟩:=placeAt hc (le_of_lt g.dp) g.tiny g.tp dim pos hd h len pts
  have r:=install hc exp bp cp unit small g j v l₀ v₀ a l₁ l₂ h₀ twice
  have i : ∃ x,x∈qs := by
    cases qs with
    | nil => simp at len;omega
    | cons x l => exact ⟨x,by simp⟩
  exact r.exactly hc kp bp cp unit i (fun x u => le_of_lt (lt_trans px (pts x u).1)) e
    g.tp g.dp g.bp g.tiny g.big (by omega) hd h₀ pe

theorem select (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (kp : 1≤K) (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (dim : n=2*m) (pos : 1≤m)
    (low : 1≤H) (hi : H^3≤(n:R)) (span : E₀ (H/4)≤(n:R))
    (l₁ : E₀ (H/4)≤b⁻¹*L₁) (l₂ : E₀ (H/4)≤b⁻¹*L₂)
    (capacity : 10^76*(n:R)^4≤K*b^2*H^2) :
    ∃ x y B,0<x ∧ x<y ∧ 2≤10^44*(n:R)^3*(y-x) ∧
      B*H^2=64*10^68*(n:R)^4 ∧
      ∀ qs : List R,qs.length=m → (∀ r∈qs,x<r ∧ r<y) → Exact hc b c L₁ L₂ K B qs := by
  obtain ⟨x,y,B,t,px,p,w,h,_,_,_,_,v⟩:=
    selectDeep hc exp kp bp cp unit small dim pos low hi span l₁ l₂ capacity
  refine ⟨x,y,B,px,p,w,h,?_⟩
  intro qs r l
  obtain ⟨v₁,v₂,a₁,a₂,g,i,j,_⟩:=v qs r l
  exact ⟨v₁,v₂,a₁,a₂,g,i,j⟩

#print axioms selectDeep
#print axioms select

end Optical.Taper.PolynomialArms

