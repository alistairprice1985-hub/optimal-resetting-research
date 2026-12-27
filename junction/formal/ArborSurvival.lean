import ArborProfile
import ArborBounded
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {W : Tree R} {P Q : Nat → Tree R}

theorem Current.mainPeak (h : Current c b d e s W P Q N)
    (hc : CompleteUnit R) (hs : 0<s) (j : b+c=1)
    (q : Closed d e Q N) (peak : Peak d s W.back X) :
    ∀ i, i≤N → 1≤pw (1+X) s (i+1)*(P (i+1)).back 0 := by
  have z := (h.back _ (Nat.zero_le _)).length
  have a : Limb d s W.back (fun i => (P i).back) (fun i => (Q i).back) N :=
    ⟨by rw [h.seed],h.back,fun i k =>
      (h.positive hc hs q (i+1) (by omega)).2.2.1 0 ⟨le_refl _,z⟩,q.back⟩
  have t := h.cut (le_of_lt peak.inside.1) peak.inside.2
    (h.side _ (Nat.zero_le _)).length (le_refl _)
  exact t.mainLower hc hs j q.side (a.lower hc hs peak)

theorem Current.sidePeak (h : Current c b d e s W P Q N)
    (hc : CompleteUnit R) (hs : 0<s) (q : Closed d e Q N) (peak : Peak e s W.side X) :
    ∀ i, i≤N → c≤pw (c+X) s (i+1)*(P (i+1)).back 0 := by
  have z := (h.side _ (Nat.zero_le _)).length
  have a : Limb e s W.side (fun i => (P i).side) (fun i => (Q i).side) N :=
    ⟨by rw [h.seed],h.side,fun i k =>
      (h.positive hc hs q (i+1) (by omega)).2.2.2 0 ⟨le_refl _,z⟩,q.side⟩
  have t := h.cut (h.back _ (Nat.zero_le _)).length (le_refl _)
    (le_of_lt peak.inside.1) peak.inside.2
  exact t.remoteLower hc hs q.back (a.lower hc hs peak)

theorem Current.low (h : Current c b d e s W P Q N) (hc : CompleteUnit R)
    (hs : 0<s) (q : Closed d e Q N) (j : b+c=1)
    (m : Mode d s W.back ∨ Mode e s W.side) :
    ∃ X, 0<X ∧ s*X^2≤16 ∧ ∀ i, i≤N → c≤pw (1+X) s (i+1)*(P (i+1)).back 0 := by
  have y := (h.bridge _ (Nat.zero_le _)).length
  rcases m with t|t
  · obtain ⟨X,k,w⟩ := t.peak hc hs (h.back _ (Nat.zero_le _)).floor
    exact ⟨X,k.inside.1,w,fun i l => le_trans (by grind : c≤1) (h.mainPeak hc hs j q k i l)⟩
  obtain ⟨X,k,w⟩ := t.peak hc hs (h.side _ (Nat.zero_le _)).floor
  refine ⟨X,k.inside.1,w,?_⟩
  intro i l
  have z := (h.back _ l).length
  have v := (h.positive hc hs q (i+1) (by omega)).2.2.1 0 ⟨le_refl _,z⟩
  exact le_trans (h.sidePeak hc hs q k i l) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by grind : c+X≤1+X)
      (le_of_lt (Moments.power_pos (show 0<2*s by grind) _))) v)

#print axioms Current.low

end Arbor
