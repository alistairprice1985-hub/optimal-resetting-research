import PrismNear
import PrismGates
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

theorem fullGrowth (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (u : Realizes α U) (z : Profile U) (hr : 0<r)
    (hs : 0<s) (w : s≤r) (h : High.AtMost r a (U r)) (j : a≤4)
    (v : (U s).v≤2) (l : 0≤t) (q : t≤9*r) (a₁ : 1≤A) (k : t≤A*s) :
    (U t).v≤2^68*A^4 := by
  have g := le_trans h.2 (mul_le_mul_of_nonneg_right j h.1)
  have m : ∀ x,0<x → x≤r → x≤A*s → (U x).v≤2^4*A^4 := by
    intro x i y b
    have := powerBound hc p u i y hs a₁ b g
    have := mul_le_mul_of_nonneg_left v (High.pow_nn (show 0≤A by grind) 4)
    have := High.pow_nn (show 0≤A by grind) 4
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
  by_cases y : t=0
  · have := seriesMono u p.nn l (show t≤s by grind)
    have := m s hs w (by have := mul_le_mul_of_nonneg_right a₁ (le_of_lt hs); grind)
    grind
  exact le_trans (m t (by grind) (by grind) k) f

theorem Frame.polynomial (p : Frame L ρ T φ) (hc : CompleteUnit R) (hr : 0<r)
    (hs : 0<s) (w : s≤r)
    (g : High.AtMost r a (T r).C) (h : High.AtMost r b (T r).S)
    (i : a≤4) (j : b≤4) (u : (T s).C.v≤2) (v : (T s).S.v≤2)
    (l : 0≤t) (q : t≤9*r) (a₁ : 1≤A) (k : t≤A*s) :
    (T t).C.v≤2^68*A^4 ∧ (T t).S.v≤2^68*A^4 := by
  obtain ⟨_,_,d⟩ := regPair hc p.length p.density
  obtain ⟨x,y⟩ := p.profiles hc
  exact ⟨fullGrowth hc (d.cos.entire (endpoint p.length)) (p.cos hc p.density)
    x hr hs w g i u l q a₁ k,
    fullGrowth hc (d.sin.entire (endpoint p.length)) (p.sin hc p.density)
    y hr hs w h j v l q a₁ k⟩

end Prism
