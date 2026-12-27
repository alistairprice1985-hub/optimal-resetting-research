import HighScale
import GeoStep
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Geo
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {K L m a b x y u v H : R} {g : R → R}

/-- Patching a monotone comparison on short intervals. No continuity
is necessary. -/
theorem patch {d : R} (hc : CompleteUnit R) (len : 0 < L)
    (hd : 0 < d) (near : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → b-a < d → g a ≤ g b) :
    g 0 ≤ g L := by
  let S := fun t => 0 ≤ t ∧ t ≤ L ∧ g 0 ≤ g t
  have zero : S 0 := ⟨by grind,by grind,by grind⟩
  obtain ⟨s,u,l⟩ := High.boundedLub hc S zero len (fun _ h => ⟨h.1,h.2.1⟩)
  have slim := l L (fun _ h => h.2.1)
  have pos := u 0 zero
  have found : ∃ t, S t ∧ s-d < t := by
    apply Classical.byContradiction
    intro h
    have le := l (s-d) (by
      intro x hx
      by_cases e : s-d < x
      · exact False.elim (h ⟨x,hx,e⟩)
      grind)
    grind
  obtain ⟨t,ht,j⟩ := found
  have st := u t ht
  have q := le_trans ht.2.2 (near t s ht.1 st slim (by grind))
  by_cases e : s=L
  · rw [← e]
    exact q
  obtain ⟨w,wp,wd,wl⟩ := smaller hd (show 0 < L-s by grind)
  have ss : S (s+w) :=
    ⟨by grind,by grind,le_trans q (near s _ pos (by grind) (by grind) (by grind))⟩
  have := u _ ss
  grind

theorem compare {C : R} (hc : CompleteUnit R) (len : 0 < L)
    (cost : 0 < C)
    (near : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → g a - g b ≤ C*(b-a)^2) :
    g 0 ≤ g L := by
  by_cases k : g L < g 0
  · let p := g 0-g L
    have hp : 0 < p := by unfold p; grind
    have lt : 0 < 2*L*C := mul_pos (by grind) cost
    let d := p*(2*L*C)⁻¹
    have pd : 0 < d := mul_pos hp (inv_pos_iff.mpr lt)
    have span : 2*L*C*d=p := by
      have := Field.inv_mul_cancel (a:=2*L*C) (by grind)
      unfold d; grind
    have h := patch (g:=fun x => 2*L*g x+p*x) hc len pd (by
      intro a b ha ab bl gap
      have v := mul_lt_mul_of_pos_left gap lt
      rw [span] at v
      have h1 := mul_le_mul_of_nonneg_right (le_of_lt v) (show 0 ≤ b-a by grind)
      have h2 := mul_le_mul_of_nonneg_left (near a b ha ab bl) (show 0 ≤ 2*L by grind)
      grind)
    have := mul_pos len hp
    unfold p at *
    grind
  grind

#print axioms compare
end Short.Geo
