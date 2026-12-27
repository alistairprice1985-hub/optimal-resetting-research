import OpticFloor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C' D H K L M X Y Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {f g F G w₀ w₁ E₀ : R → R} {p l τ : Nat → R}

/-- A positive-density patch forces a load at the attachment even if
    there is arbitrary slower material between it and the attachment. -/
theorem localFloor (p : Trace w₀ L K r f g)
    (i : 0 ≤ A) (h : 0 < δ) (len : A + δ ≤ L)
    (_ap : 0 ≤ a) (reach : 2*a*(A+δ) ≤ 1) (supply : 2*a ≤ δ*P)
    (mass : ∀ t, A < t → t < A+δ → P ≤ w₀ t*r) :
    a ≤ -g 0 := by
  by_cases win : a ≤ -g 0
  · exact win
  have h0 : 0 ≤ A+δ := by grind
  have a0 := (p.dec (le_refl 0) h0 len).1
  rw [p.origin] at a0
  have m := mul_le_mul_of_nonneg_left (show -a ≤ g 0 by grind) h0
  have t : 1 ≤ 2*f (A+δ) := by grind
  have hc := p.d.complete
  obtain ⟨u,j,v⟩ := p.edge.second
  have a1 := riseOpen hc
    ((j.scale hc 2).minus ((Pr.ident (L:=L) hc).scale hc P) hc)
    i (show A≤A+δ by grind) len (by
      intro x l y
      have b : Inside L x := ⟨by grind, by grind⟩
      have d := p.down b.1 (le_of_lt y) len
      have k := mul_le_mul_of_nonneg_left (show 1≤2*f x by grind)
        (mul_nonneg (p.d.nn x b) p.rp)
      have q := mass x l y
      rw [v _ b]
      grind)
  have a2 := p.inc (le_refl _) i (show A≤L by grind)
  have a3 := p.neg (x:=A+δ) ⟨h0,len⟩
  grind

/-- Dichotomy between a terminal of insufficient length to attenuate
    the field and one long enough to use just its initial part. -/
theorem patchFloor (p : Trace w₀ L K r f g)
    (ap : 0 ≤ a) (h : 0 < Δ) (len : Δ ≤ L)
    (thick : 4*a^2 ≤ P) (supply : 2*a ≤ Δ*P)
    (mass : ∀ t, 0 < t → t < L → P ≤ w₀ t*r) :
    a ≤ -g 0 := by
  by_cases small : 2*a*Δ ≤ 1
  · exact localFloor (A:=0) (δ:=Δ) p (le_refl _) h (by grind) ap (by grind) supply
      (fun x i j => mass x i (by grind))
  have a0 : 0 < 2*a := (mul_lt_mul_iff_of_pos_right h).mp (by grind)
  have e := Field.mul_inv_cancel (show 2*a ≠ 0 by grind)
  have z := inv_pos_iff.mpr a0
  have l : (2*a)⁻¹ ≤ Δ := (mul_le_mul_iff_of_pos_left a0).mp (by grind)
  apply localFloor (A:=0) (δ:=(2*a)⁻¹) (P:=P) p (le_refl _) z (by grind) ap (by grind)
  · apply (mul_le_mul_iff_of_pos_left a0).mp
    rw [←Semiring.mul_assoc (2*a) ((2*a)⁻¹),e]
    grind
  intro t i j
  exact mass _ i (by grind)

theorem terminalFloor (p : Trace w₀ L K r f g)
    (u : ∀ t, 0 < t → t < L → w₀ t = T)
    (_bp : 0 < B) (eq : r*B = x^2-1)
    (xp : 1 ≤ x) (cut : 1 ≤ e*x)
    (h : 0 < Δ) (len : Δ ≤ L)
    (cap : 256*B ≤ T) (mass : 16*e*B ≤ Δ*T) :
    8*(x-1) ≤ -g 0 := by
  apply patchFloor (P:=T*r) p (by grind) h len
  · have := mul_le_mul_of_nonneg_right cap p.rp
    grind
  · have ep : 0≤e := by
      by_cases he : 0≤e
      · exact he
      have := mul_nonneg (show 0≤ -e by grind) (show 0≤x by grind)
      grind
    have m := mul_le_mul_of_nonneg_right mass p.rp
    have w := mul_le_mul_of_nonneg_right cut (show 0≤x-1 by grind)
    have y := mul_nonneg ep (show 0≤x-1 by grind)
    have := congrArg (fun a=>e*a) eq
    grind
  intro t l i
  rw [u _ l i]
  exact le_refl _

#print axioms localFloor
#print axioms terminalFloor
end Optical.Taper.End
