import PlaceBand
import PlaceList
import PlaceWidth
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w δ A : R} {j i n m k : Nat}

variable [Euclidean R] {qs : List R} {τ : Nat → R}

/-- Any allowed positive radius works, with the entire open image of
    (−δ,δ) available for prescription. The list order and multiplicities
    are recorded by adjacent identical pairs. -/
theorem placeAt (hc : CompleteUnit R) (hd : 0≤d) (small : 32*d≤1) (ht : 0<t)
    (hn : n=2*k) (hk : 1≤k) (a : 0<δ) (b : 4*δ*(n:R)≤1)
    (l : qs.length=k) (h : ∀ r∈qs,rate t d (-δ)<r ∧ r<rate t d δ) :
    ∃ τ,Nodes (band d n) δ τ n ∧ PairedList (rate t d) qs τ ∧ Contact.Pairs τ n ∧
      (∀ r,r∈qs ↔ ∃ i,i<n ∧ r=rate t d (τ i)) := by
  have i := natCast_le_natCast_of_le (R:=R) 1 n (by omega)
  rw [Semiring.natCast_one] at i
  have p : 2*qs.length=n := by omega
  obtain ⟨τ,w,y⟩ := pairedNodes (qs:=qs) (le_of_lt a) (by rw [p];exact b)
    (fun r j => inBand hc i hd small ht a b (h r j).1 (h r j).2)
  exact ⟨τ,by rw [p] at w;exact w,y,by rw [←p];exact y.pairs,
    by rw [←p];exact y.image⟩

/-- A fixed interval and radius for every prescribed rate list. -/
theorem placeFixed (hc : CompleteUnit R) (hd : 0≤d) (small : 32*d≤1) (ht : 0<t)
    (hn : n=2*k) (hk : 1≤k) :
    ∃ x y δ,0<x ∧ x<rate t d 0 ∧ rate t d 0<y ∧ 0<δ ∧ 4*δ*(n:R)=1 ∧
    ∀ qs : List R,qs.length=k → (∀ r∈qs,x<r ∧ r<y) →
      ∃ τ,Nodes (band d n) δ τ n ∧ PairedList (rate t d) qs τ ∧ Contact.Pairs τ n ∧
        (∀ r,r∈qs ↔ ∃ i,i<n ∧ r=rate t d (τ i)) := by
  have i := natCast_le_natCast_of_le (R:=R) 1 n (by omega)
  rw [Semiring.natCast_one] at i
  obtain ⟨δ,a,b⟩ := nodeRadius i
  have e : 4*δ*(n:R)≤1 := by rw [b];exact le_refl _
  obtain ⟨l,p,q⟩ := bandInterval i hd small ht a e
  exact ⟨_,_,δ,l,p,q,a,b,fun _ => placeAt hc hd small ht hn hk a e⟩

theorem prescribe (hc : CompleteUnit R) (hd : 0<d) (small : 32*d≤1) (ht : 0<t)
    (hn : n=2*k) (hk : 1≤k) :
    ∃ x y,0<x ∧ x<y ∧ ∀ qs : List R,qs.length=k → (∀ r∈qs,x<r ∧ r<y) →
      ∃ δ τ,Nodes (band d n) δ τ n ∧ Contact.Pairs τ n ∧
        (∀ r,r∈qs ↔ ∃ i,i<n ∧ r=rate t d (τ i)) := by
  obtain ⟨x,y,δ,l,p,q,_,_,h⟩ := placeFixed hc (le_of_lt hd) small ht hn hk
  refine ⟨x,y,l,by grind,?_⟩
  intro qs j u
  obtain ⟨τ,a,_,b,e⟩ := h qs j u
  exact ⟨δ,τ,a,b,e⟩

theorem placedZeros (ht : 0<t) (nodes : Nodes (band d n) δ τ n)
    (pairs : Contact.Pairs τ n) (image : ∀ r,r∈qs ↔ ∃ i,i<n ∧ r=rate t d (τ i))
    (h : -1<y) (e : y<1) :
    chain τ n y=0 ↔ rate t d y∈qs := by
  rw [(Contact.sign pairs y).2,image]
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨i,j,rfl⟩
  rintro ⟨i,j,r⟩
  have a := (nodes.inside i j).1
  exact ⟨i,j,rateInjective ht h e a.1 a.2.1 r⟩

theorem placedPositive (ht : 0<t) (nodes : Nodes (band d n) δ τ n)
    (pairs : Contact.Pairs τ n) (image : ∀ r,r∈qs ↔ ∃ i,i<n ∧ r=rate t d (τ i))
    (h : -1<y) (e : y<1) (j : rate t d y∉qs) :
    0<chain τ n y := by
  have := (Contact.sign pairs y).1
  have := placedZeros ht nodes pairs image h e
  grind

theorem distinctPlacement (hc : CompleteUnit R) (hd : 0<d) (small : 32*d≤1)
    (ht : 0<t) (hn : n=2*k) (hk : 1≤k) :
    ∃ qs : List R, ∃ δ τ, qs.length=k ∧ qs.Nodup ∧ (∀ r∈qs,0<r) ∧
      Nodes (band d n) δ τ n ∧ Contact.Pairs τ n ∧
        (∀ r,r∈qs ↔ ∃ i,i<n ∧ r=rate t d (τ i)) := by
  obtain ⟨x,y,l,j,w⟩ := prescribe hc hd small ht hn hk
  obtain ⟨qs,m,v,u⟩ := chooseDistinct j k
  obtain ⟨δ,τ,i⟩ := w qs m u
  exact ⟨qs,δ,τ,m,v,fun r h => lt_trans l (u r h).1,i⟩
#print axioms prescribe
#print axioms placedZeros
#print axioms distinctPlacement

/-- A uniform quantitative version. In particular, the interval does
    not shrink further when a particular list consists of nearby rates. -/
theorem prescribeWide (hc : CompleteUnit R) (hd : 0≤d) (small : 32*d≤1) (ht : 0<t)
    (hn : n=2*k) (hk : 1≤k) :
    ∃ x y δ,0<x ∧ x<y ∧ 2*t≤(n:R)*(y-x) ∧ 0<δ ∧ 4*δ*(n:R)=1 ∧
    ∀ qs : List R,qs.length=k → (∀ r∈qs,x<r ∧ r<y) →
      ∃ τ,Nodes (band d n) δ τ n ∧ PairedList (rate t d) qs τ ∧ Contact.Pairs τ n ∧
        (∀ r,r∈qs ↔ ∃ i,i<n ∧ r=rate t d (τ i)) := by
  have i := natCast_le_natCast_of_le (R:=R) 1 n (by omega)
  rw [Semiring.natCast_one] at i
  obtain ⟨δ,a,b⟩ := nodeRadius i
  have e : 4*δ*(n:R)≤1 := by rw [b];exact le_refl _
  obtain ⟨l,p,q⟩ := bandInterval i hd small ht a e
  exact ⟨_,_,δ,l,lt_trans p q,placeWidth ht i a b d,a,b,fun _ => placeAt hc hd small ht hn hk a e⟩
#print axioms prescribeWide
end Optical.Taper
