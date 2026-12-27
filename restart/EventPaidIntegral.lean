import TransientExpectation
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Transient
namespace EventPaid
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Stieltjes bounds for integrating a decreasing function V against
a cumulative function W. Both applications below have W(0) = 0. -/
def Bracket (W V F : R → R) :=
  F 0 = 0 ∧ ∀ t d, 0 ≤ t → 0 ≤ d →
    (W (t+d)-W t)*V (t+d) ≤ F (t+d)-F t ∧
    F (t+d)-F t ≤ (W (t+d)-W t)*V t

theorem extend (hc : CompleteUnit R) {δ : R} (hd : 0 < δ) (P : R → Prop) (zero : P 0)
    (step : ∀ t d, 0 ≤ t → 0 ≤ d → d ≤ δ → P t → P (t+d))
    (x : R) (hx : 0 ≤ x) : P x := by
  obtain ⟨n,hn⟩ := arch hc _ (mul_pos (show 0 < x+1 by grind) (inv_pos_iff.mpr hd))
  have big := (mul_inv_lt_iff_lt_mul _ _ hd).mp hn
  have aux (k : Nat) : ∀ t, 0 ≤ t → t ≤ (k:R)*δ → P t := by
    induction k with
    | zero =>
      intro t h ht
      rw [Semiring.natCast_zero] at ht
      rw [show t=0 by grind]
      exact zero
    | succ k ih =>
      intro t h ht
      rw [Semiring.natCast_succ] at ht
      by_cases s : t ≤ δ
      · have := step 0 t (by grind) h s zero
        rwa [show 0+t=t by grind] at this
      · have i := ih (t-δ) (by grind) (by grind)
        have := step (t-δ) δ (by grind) (by grind) (by grind) i
        rwa [show t-δ+δ=t by grind] at this
  exact aux n x hx (by grind)

variable {W V F G : R → R} {c : R}

theorem Bracket.le (hc : CompleteUnit R) (hF : Bracket W V F) (hG : Bracket W V G)
    (zero : W 0=0) (mono : ∀ t d, 0 ≤ t → 0 ≤ d → W t ≤ W (t+d))
    (nn : 0 ≤ c) (lip : ∀ t d, 0 ≤ t → 0 ≤ d → V t - V (t+d) ≤ c*d)
    (x : R) (hx : 0 ≤ x) : F x ≤ G x := by
  apply Classical.byContradiction
  intro bad
  have wp := mono 0 x (by grind) hx
  rw [zero,show 0+x=x by grind] at wp
  have pp : 0 < W x+1 := by grind
  obtain ⟨η,hη,h1,_⟩ := smaller
    (mul_pos (show 0 < F x-G x by grind) (inv_pos_iff.mpr pp)) zero_lt_one
  have tiny := (lt_mul_inv_iff_mul_lt _ _ pp).mp h1
  have cp : 0 < c+1 := by grind
  let δ := η*(c+1)⁻¹
  have dp : 0 < δ := mul_pos hη (inv_pos_iff.mpr cp)
  have size : δ*(c+1) = η := by
    have := Field.inv_mul_cancel (show c+1 ≠ 0 by grind)
    unfold δ; grind
  have b : F x-G x ≤ η*W x := by
    apply extend hc dp (fun t => F t-G t ≤ η*W t) _ _ x hx
    · rw [hF.1,hG.1,zero]; grind
    · intro t d ht hd ds h
      have a := (hF.2 t d ht hd).2
      have b := (hG.2 t d ht hd).1
      have e := lip t d ht hd
      have := mul_le_mul_of_nonneg_left ds nn
      have m : V t-V (t+d) ≤ η := by grind
      have w := mono t d ht hd
      have := mul_le_mul_of_nonneg_left m (show 0 ≤ W (t+d)-W t by grind)
      grind
  grind

theorem Bracket.unique (hc : CompleteUnit R) (hF : Bracket W V F) (hG : Bracket W V G)
    (zero : W 0=0) (mono : ∀ t d, 0 ≤ t → 0 ≤ d → W t ≤ W (t+d))
    (nn : 0 ≤ c) (lip : ∀ t d, 0 ≤ t → 0 ≤ d → V t - V (t+d) ≤ c*d)
    (x : R) (hx : 0 ≤ x) : F x = G x := by
  have := hF.le hc hG zero mono nn lip x hx
  have := hG.le hc hF zero mono nn lip x hx
  grind

#print axioms Bracket.unique
end EventPaid
