import PrismDiskPath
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

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable {α : Nat → R}

theorem weightedGrowth (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (u : Realizes α U) (z : Profile U) (hr : 0<r)
    (hs : 0<s) (w : s≤r) (h : High.AtMost r a (U r)) (j : a≤4)
    (y : 0≤c) (v : (U s).v≤2*c) (l : 0≤t) (q : t≤9*r) (a₁ : 1≤A) (k : t≤A*s) :
    (U t).v≤2^68*A^4*c := by
  have g := le_trans h.2 (mul_le_mul_of_nonneg_right j h.1)
  have m : ∀ x,0<x → x≤r → x≤A*s → (U x).v≤2^4*A^4*c := by
    intro x i o b
    have := powerBound hc p u i o hs a₁ b g
    have := mul_le_mul_of_nonneg_left v (High.pow_nn (show 0≤A by grind) 4)
    have := mul_nonneg (High.pow_nn (show 0≤A by grind) 4) y
    grind
  by_cases i : r≤t
  · have := (z.growth hr h j t (lt_of_lt_of_le hr i) q).2
    have := mul_le_mul_of_nonneg_left (m r hr (le_refl _) (le_trans i k))
      (High.pow_nn (show (0:R)≤2 by grind) 64)
    grind
  have e := seriesMono u p.nn l (show t≤r by grind)
  have f := mul_le_mul_of_nonneg_right
    (High.pow_mono (show (1:R)≤2 by grind) (show 4≤68 by omega))
    (High.pow_nn (show 0≤A by grind) 4)
  have f := mul_le_mul_of_nonneg_right f y
  by_cases i' : t=0
  · have := seriesMono u p.nn l (show t≤s by grind)
    have := m s hs w (by have := mul_le_mul_of_nonneg_right a₁ (le_of_lt hs); grind)
    grind
  exact le_trans (m t (by grind) (by grind) k) f


theorem arc (p : Frame c ρ T φ) (hc : CompleteUnit R)
    (hc₁ : 0<c) (h : c≤1) (k : ∀ x,Inside c x → ρ x≤K) (hr : 0<r)
    (hs : 0<s) (w : s≤r) (e : 2*K*s≤1) (j : φ r≤3)
    (l : 0≤t) (q : t≤9*r) (a₁ : 1≤A) (v : t≤A*s) :
    c⁻¹*(T t).S.v≤2^68*A^4 := by
  obtain ⟨_,_,d⟩ := regPair hc p.length p.density
  have o := (p.valid hc hr).bounds (le_of_lt hr)
  obtain ⟨_,_,_,b⟩ := p.near hc h k (le_of_lt hs) e
  have z := weightedGrowth hc (d.sin.entire (endpoint p.length)) (p.sin hc p.density)
    (p.profiles hc).2 hr hs w o.shi (by grind) (le_of_lt hc₁) (by grind) l q a₁ v
  apply (mul_le_mul_iff_of_pos_left hc₁).mp
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)]
  grind

end Prism
