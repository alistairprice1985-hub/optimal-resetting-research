import WitnessSquare
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable [Euclidean R] {u v' : C R} {P S V W' X' Y' : J2 R}

theorem timeBound (p : 32≤B) (h : mag u≤B) :
    Bounded B 1 (clock u) := by
  refine ⟨Size.mk h,Size.mk ?_,Size.mk ?_⟩
  · change mag (real (1:R)) ≤ B
    rw [magReal zero_le_one]
    grind
  change mag (real (0:R)) ≤ B
  rw [magReal (le_refl _)]
  grind

structure ProductJets (B : R) (z : C R) (S V W x y : J2 R) : Prop where
  time : mag z≤B
  path : Bounded B 1 S
  center : Bounded B 1 V
  interaction : Bounded B 1 W
  left : Bounded B 1 x
  right : Bounded B 1 y

theorem ProductJets.response (h : ProductJets B u S V W' X' Y') (p : 32≤B) :
    Bounded B 14 (times (responseJet u V W' X') Y') := by
  have l : 2≤B := by grind
  have a : Bounded B 5 (times (clock u) X') := (timeBound p h.time).mul h.left l
  have b : Bounded B 9 (times W' (times (clock u) X')) := h.interaction.mul a l
  exact ((h.center.up l (show 1≤9 by omega)).add b l).mul h.right l

theorem ProductJets.direct (h : ProductJets B u S V W' X' Y') (p : 32≤B)
    (a : Bounded B 1 P) : Size B 15 1 (derivative u P S V W' X' Y') := by
  have l : 2≤B := by grind
  have t := (a.up l (show 1≤5 by omega)).add (h.path.mul h.left l) l
  exact ((t.up l (show 6≤14 by omega)).add (h.response p) l).fst

theorem ProductJets.side (h : ProductJets B u S V W' X' Y') (p : 32≤B)
    (q : SquareSum B v') (l : 0≤α) (r : α≤1) :
    Size B 19 1 (v'+real α*correction u S V W' X' Y') := by
  have t : 2≤B := by grind
  have b := h.response p
  have c : Size B 17 1 (correction u S V W' X' Y') :=
    Size.sum t ((h.path.val.times b.snd).up t (show 15≤16 by omega))
      (((Size.two t).times h.path.fst).times b.fst)
  have a : Size B 1 1 (real α) := Size.mk (by rw [magReal l]; grind)
  exact Size.sum t ((q.bound p).up t (show 11≤18 by omega)) (a.times c)

#print axioms ProductJets.side

end Witness
