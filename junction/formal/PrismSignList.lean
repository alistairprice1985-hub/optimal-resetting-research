import PrismSignPair
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {δ : R} {β ν : Nat → R} {m : Nat} {B₀ : Map R}

structure Coloring (f : R → R) (ν : Nat → R) (n : Nat) (δ : R)
    (β : Nat → R) (m : Nat) (w : R) : Prop where
  orient : w=1 ∨ w= -1
  sorted : ∀ i j,i<j → j<m → β i<β j
  cuts : ∀ i,i<m → 0<β i ∧ β i≤64*δ ∧ f (β i)=0
  sign : ∀ i,i<n → 0≤w*Tower.product β δ m (-(ν i))*f (ν i)
  last : ∃ k,k<n ∧ f (ν k)≠0 ∧ (∀ i,i<m → β i<ν k) ∧
    ∀ i,i<n → f (ν i)≠0 → ν i≤ν k

theorem Coloring.next (g : Coloring f ν n δ β m w)
    (hc : CompleteUnit R) (h : 0<δ) (q : Keeps f (64*δ))
    (p : ∀ i,i<n+1 → 0<ν i ∧ ν i≤64*δ) (o : ∀ i j,i<j → j<n+1 → ν i≤ν j) :
    ∃ β' m',Coloring f ν (n+1) δ β' m' w := by
  obtain ⟨k,t,e,v,l⟩ := g.last
  have a := o k n t (by omega)
  by_cases b : 0≤w*Tower.product β δ m (-(ν n))*f (ν n)
  · refine ⟨β,m,g.orient,g.sorted,g.cuts,?_,?_⟩
    · intro i hi
      by_cases j : i=n
      · rw [j]; exact b
      exact g.sign i (by omega)
    by_cases c : f (ν n)=0
    · refine ⟨k,by omega,e,v,?_⟩
      intro i hi r
      by_cases j : i=n
      · rw [j] at r; contradiction
      exact l i (by omega) r
    refine ⟨n,by omega,c,fun i hi => lt_of_lt_of_le (v _ hi) a,?_⟩
    intro i hi _
    by_cases j : i=n
    · rw [j]; exact le_refl _
    exact o i n (by omega) (by omega)
  obtain ⟨z,i,j,r⟩ := newCut hc h q a (p k (by omega)).1 (p n (by omega)).2
    (fun i hi => ⟨(g.cuts i hi).1,v i hi⟩) g.orient (g.sign k t) e (by grind)
  let β' := fun i => if i=m then z else β i
  have eq (i : Nat) (hi : i<m) : β' i=β i := if_neg (by omega)
  have u : β' m=z := if_pos rfl
  have x (i : Nat) (hi : i<m+1) : β' i≤z := by
    by_cases c : i=m
    · rw [c,u]; exact le_refl _
    rw [eq _ (by omega)]; have := v i (by omega); grind
  have d := inv_pos_iff.mpr (show 0<z+δ by have := (p k (by omega)).1; grind)
  refine ⟨β',m+1,g.orient,?_,?_,?_,?_⟩
  · intro i' j' ij hj
    rw [eq i' (by omega)]
    by_cases c : j'=m
    · rw [c,u]; have := v i' (by omega); grind
    rw [eq _ (by omega)]
    exact g.sorted _ _ ij (by omega)
  · intro i' hi
    by_cases c : i'=m
    · rw [c,u]; exact ⟨by have := (p k (by omega)).1; grind,by have := (p n (by omega)).2; grind,r⟩
    rw [eq _ (by omega)]; exact g.cuts _ (by omega)
  · intro i' hi
    rw [Tower.product,u,appendProduct eq]
    by_cases c : i'=n
    · rw [c]
      have := mul_pos (show 0< -(w*Tower.product β δ m (-(ν n))*f (ν n)) by grind)
        (mul_pos (show 0<ν n-z by grind) d)
      grind
    by_cases h : f (ν i')=0
    · rw [h]; grind
    have := l _ (by omega : i'<n) h
    have := mul_nonneg (g.sign i' (by omega)) (le_of_lt (mul_pos (show 0< -(ν i')+z by grind) d))
    grind
  refine ⟨n,by omega,?_,fun i hi => lt_of_le_of_lt (x _ hi) j,?_⟩
  · intro y; rw [y] at b; grind
  intro i' hi _
  by_cases c : i'=n
  · rw [c]; exact le_refl _
  exact o i' n (by omega) (by omega)

#print axioms Coloring.next

end Prism
