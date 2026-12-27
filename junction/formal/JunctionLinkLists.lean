import JunctionLinkCurve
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
namespace JunctionLink
open Short
variable {τ : Nat → R} {F₀ X₀ X₁ X₂ : R → Jet R}
variable {Q₀ : R → R → Occ.Obs R → R}

/-- Sort an arbitrary finite collection of distinct rates. -/
theorem sortRates {l : List R} (h : l.Nodup) :
    ∃ v : List R, v.Perm l ∧ v.Pairwise (· < ·) := by
  classical
  let cmp := fun x y : R => decide (x≤y)
  have t (x y z : R) (i : cmp x y) (j : cmp y z) : cmp x z := by
    exact decide_eq_true (le_trans (_root_.of_decide_eq_true i) (_root_.of_decide_eq_true j))
  have e (x y : R) : (cmp x y || cmp y x)=true := by
    simp [cmp]; grind
  have p := List.mergeSort_perm l cmp
  have q := List.pairwise_mergeSort (le:=cmp) t e l
  have a : (l.mergeSort cmp).Pairwise (· ≠ ·) := p.symm.nodup h
  refine ⟨_,p,List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj l
  have u := List.pairwise_iff_getElem.mp q i j hi hj l
  have v := List.pairwise_iff_getElem.mp a i j hi hj l
  have := _root_.of_decide_eq_true u
  grind

theorem listRoots {l : List R} (h : l.Pairwise (· < ·))
    (a : ∀ x,x∈l → 0<x ∧ m 1 x=0) :
    ∃ t τ,Moments.Roots (Moments.Stationary m) l.length t τ := by
  let τ := fun i => if e : i<l.length then l[i] else 0
  have u (i : Nat) (hi : i<l.length) : τ i=l[i] := dif_pos hi
  have b (i : Nat) (hi : i<l.length) : 0<τ i ∧ m 1 (τ i)=0 :=
    a _ (List.mem_of_getElem (u i hi).symm)
  have s (i j : Nat) (v : i<j) (w : j<l.length) : τ i<τ j := by
    rw [u i (by omega),u j w]; exact List.pairwise_iff_getElem.mp h _ _ _ _ v
  have o (i j : Nat) (v : i≤j) (w : j<l.length) : τ i≤τ j := by
    by_cases k : i=j
    · rw [k]; exact le_refl _
    exact le_of_lt (s i j (by omega) w)
  refine ⟨τ (l.length-1),τ,fun i hi => ⟨(b i hi).1,o _ _ (by omega) (by omega)⟩,o,?_⟩
  intro i j v w e
  have k : i=j := by
    by_cases k : i=j
    · exact k
    have := s _ _ (by omega : i<j) w
    grind
  rw [k,Nat.sub_self]
  exact (b j w).2

#print axioms sortRates
#print axioms listRoots
end JunctionLink

end Prism
