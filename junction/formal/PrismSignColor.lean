import PrismSignList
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

theorem color (hc : CompleteUnit R) (h : 0<δ) (q : Keeps f (64*δ))
    (p : ∀ i,i<n → 0<ν i ∧ ν i≤64*δ) (o : ∀ i j,i<j → j<n → ν i≤ν j) :
    (∀ i,i<n → f (ν i)=0) ∨ ∃ β m w, Coloring f ν n δ β m w := by
  induction n with
  | zero => left; intro i hi; omega
  | succ n ih =>
    rcases ih (fun i hi => p i (by omega)) (fun i j ij hj => o i j ij (by omega)) with d|⟨β,m,w,g⟩
    · by_cases e : f (ν n)=0
      · left; intro i hi
        by_cases j : i=n
        · rw [j]; exact e
        exact d i (by omega)
      right
      have a : ∃ w : R,(w=1 ∨ w= -1) ∧ 0≤w*f (ν n) := by
        by_cases b : 0≤f (ν n)
        · exact ⟨1,Or.inl rfl,by grind⟩
        exact ⟨-1,Or.inr rfl,by grind⟩
      obtain ⟨w,u,v⟩ := a
      refine ⟨fun _ => 0,0,w,u,by intros; omega,by intros; omega,?_,?_⟩
      · intro i hi
        rw [Tower.product]
        by_cases j : i=n
        · rw [j]; grind
        rw [d i (by omega)]; grind
      refine ⟨n,by omega,e,by intros; omega,?_⟩
      intro i hi r
      by_cases j : i=n
      · rw [j]; exact le_refl _
      exact o i n (by omega) (by omega)
    obtain ⟨β',m',l⟩ := g.next hc h q p o
    exact Or.inr ⟨β',m',w,l⟩

theorem scalarSigns (hc : CompleteUnit R) (h : 0<δ) (q : Keeps f (64*δ))
    (p : ∀ i,i<n → 0<ν i ∧ ν i≤64*δ) (o : ∀ i j,i<j → j<n → ν i≤ν j) :
    ∃ (m : Nat) (β : Nat → R), (∀ i j,i<j → j<m → β i<β j) ∧
      (∀ i,i<m → 0<β i ∧ β i≤64*δ ∧ f (β i)=0) ∧
      ((∀ i,i<n → 0≤Tower.product β δ m (-(ν i))*f (ν i)) ∨
      (∀ i,i<n → Tower.product β δ m (-(ν i))*f (ν i)≤0)) := by
  rcases color hc h q p o with u|⟨β,m,w,g⟩
  · refine ⟨0,fun _ => 0,by intros; omega,by intros; omega,Or.inl ?_⟩
    intro i hi; rw [u _ hi]; grind
  refine ⟨m,β,g.sorted,g.cuts,?_⟩
  rcases g.orient with j|j
  · left; intro i hi; have := g.sign _ hi; rw [j] at this; grind
  right; intro i hi; have := g.sign _ hi; rw [j] at this; grind

#print axioms scalarSigns

end Prism
