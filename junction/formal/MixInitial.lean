import Mix
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Mix
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a q u : Nat → R} {Q m x y : R} {X : Jet R}

theorem uniqueSum (a : High.Sum u x) (b : High.Sum u y) : x=y :=
  le_antisymm (a.2 y b.1) (b.2 x a.1)

theorem Has.initial (h : Has a q 0 X) (p : High.Sum a x)
    (s : High.Sum (fun i => a i*q i) y) : X.v=x ∧ -X.d=y := by
  have l : ∀ i, S 0 (q i)=1 := by
    intro i
    have := Field.inv_mul_cancel (a:=(1:R)) (by grind)
    unfold S; rw [show (1:R)+0*q i=1 by grind]; grind
  have b : f a q 0=a := by
    funext i; unfold f; rw [l i]; grind
  have c : g a q 0=(fun i => a i*q i) := by
    funext i; unfold g; rw [b,l i]; grind
  have t := h.val
  have v := h.neg
  rw [b] at t
  rw [c] at v
  exact ⟨uniqueSum t p,uniqueSum v s⟩

theorem fromMoments (hc : CompleteUnit R) (ha : ∀ i, 0 ≤ a i)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ Q) (mass : High.Sum a m)
    (moment : High.Sum (fun i => a i*q i) y) :
    ∃ X : R → Jet R, Response X ∧ (X 0).v=m ∧ -(X 0).d=y ∧
      ∀ r, 0 ≤ r → Has a q r (X r) := by
  obtain ⟨U,p,t⟩ := Data.realize hc (show Data a q Q m from ⟨ha,hq,mass.1⟩)
  obtain ⟨l,z⟩ := (t 0 (le_refl _)).initial mass moment
  exact ⟨U,p,l,z,t⟩

#print axioms fromMoments
end Short.Mix
