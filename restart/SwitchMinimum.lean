import SwitchDesignedEvents
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}


open FiniteChain
variable {cs : List R}

theorem Wins.demand {M : R → R → R} (a : Wins M z cs) (pos : ∀ c∈cs, 0<c) :
    Demand M cs (fun _ => True) := by
  intro c l
  obtain ⟨rs,e,o,m⟩ := a.1 c (pos _ l)
  refine ⟨pos _ l,rs,e,o,?_⟩
  intro x h
  have v := (m x).mpr h
  exact ⟨trivial,v.nonneg,fun y _ => v.best y⟩

theorem minimum (hc : CompleteUnit R) (z : Bool)
    (cs : List R) (pos : ∀ c∈cs, 0<c) (ne : 0<cs.length)
    (Z : Matrix R) (is : List Nat) (p : Nat → R) (nd : is.Nodup)
    (norm : normalized (fun i _ => p i) is)
    (ok : Physical (Transient.fixed Z) is (fun i _ => p i) 0)
    (w : Wins (withDelay (Transient.fixed Z) is (fun i _ => p i) 0) z cs) :
    2*cs.length+1+z.toNat ≤ is.length := by
  obtain ⟨bs,h,e,m⟩ := pack (w.demand pos)
  have a : ∀ i j, Good (Transient.fixed Z i j) := fun _ _ => Good.const _
  have b : ∀ i, Good (fun _ => p i) := fun _ => Good.const _
  cases z with
  | false =>
    have := Switch.upper hc a nd b norm ok bs h.1 h.2
    simp; omega
  | true =>
    have q := Switch.positiveUpper hc a nd b norm ok bs h.1 h.2
      (fun i l x y => w.2 rfl _ (m i l) x ((h.2 i l).2.2 x y)) (by omega)
    simp; omega

#print axioms minimum
end Switch.Design
