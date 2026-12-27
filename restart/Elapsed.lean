import EventPaidModel
import TransientGraph
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain EventPaid
namespace Restart
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {H : Mat R} {xs : List Nat} {p : Nat → R → R} {t r h m : R}

/-- Conditions stated solely in terms of transition rates, escape from
each nonempty set, and the law. The sign convention is H = -Q. -/
structure Admissible (H : Mat R) (xs : List Nat) (p : Nat → R → R) (t : R) : Prop where
  off : Off xs (fun i j => H i j t)
  row : Row xs (fun i j => H i j t)
  escape : Escapes xs (fun i j => H i j t)
  mass : ∀ i ∈ xs, 0 ≤ p i t

theorem Admissible.toPhysical (a : Admissible H xs p t) (nd : xs.Nodup) :
    Physical H xs p t :=
  ⟨(graphIff nd a.off a.row).mpr a.escape, a.row, a.mass⟩

theorem fromPhysical (a : Physical H xs p t) : Admissible H xs p t :=
  ⟨a.escape.1, a.row, necessity a.escape, a.mass⟩

/-- An elapsed-time mean defined purely by the independent race integrals
and the limit of event-truncated averages. No resolvent or balance equation
is used in this definition. The ordinary kernel uses no restart rate. -/
def Elapsed (H : Mat R) (xs : List Nat) (p : Nat → R → R) (t h r m : R) : Prop :=
  let A := fun i j => H i j t
  let u := fun i => p i t
  ∃ (D : Charge R) (S : R → R) (w j q : Nat → R),
    D.cost = h ∧ Survival S ∧ Clocks S xs A r w j q ∧
    Converges (fun n => avg xs u (elapsed xs w j q (kernel A u 0) u D n)) m

theorem limitLe {f : Nat → R} {x y : R} (a : Converges f x) (b : Converges f y) : x ≤ y := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,hi⟩ := a (x-y) (by grind)
  obtain ⟨k,hk⟩ := b 1 zero_lt_one
  have := hi (i+k) (by omega)
  have := hk (i+k) (by omega)
  grind

theorem elapsed_iff (hc : CompleteUnit R) (nd : xs.Nodup) (norm : normalized p xs)
    (ok : Admissible H xs p t) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    Elapsed H xs p t h r m ↔ m = (1+r*h)*mean H xs p t r := by
  have a := ok.toPhysical nd
  constructor
  · rintro ⟨D,S,w,j,q,e,s,c,k⟩
    have l := (fromClocks hc s nd norm a hr c D).2
    rw [withDelay_eq,e] at l
    exact le_antisymm (limitLe k l) (limitLe l k)
  · intro e
    obtain ⟨S,s,w,j,q,c⟩ := clocksExist hc a.escape hr
    have l := (fromClocks hc s nd norm a hr c (constant h hh)).2
    rw [withDelay_eq,constantCost] at l
    exact ⟨_,S,w,j,q,constantCost h hh,s,c,e.symm ▸ l⟩

theorem active_iff (hc : CompleteUnit R) (nd : xs.Nodup) (norm : normalized p xs)
    (ok : Admissible H xs p t) (hr : 0 ≤ r) :
    Elapsed H xs p t 0 r m ↔ m = mean H xs p t r := by
  rw [elapsed_iff hc nd norm ok hr (by grind)]
  grind

#print axioms elapsed_iff
#print axioms active_iff
end Restart
