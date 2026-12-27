import PrismPathBound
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

theorem budgets (k : 0<K) (z : 1≤K*r) (l : 0≤t) (u : t≤9*(K*r)) :
    ∃ s,0<s ∧ s≤r ∧ 2*K*s≤1 ∧ 0≤K⁻¹*t ∧ K⁻¹*t≤9*r ∧ K⁻¹*t≤(1+2*t)*s := by
  have h := inv_pos_iff.mpr k
  let s := (2*K)⁻¹
  have y : 0<2*K := by grind
  have v : 0<s := inv_pos_iff.mpr y
  have d : 2*K*s=1 := Field.mul_inv_cancel (by grind)
  have f : K*(K⁻¹*t)=t := by rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  refine ⟨s,v,(mul_le_mul_iff_of_pos_left y).mp (by grind),by grind,
    mul_nonneg (le_of_lt h) l,(mul_le_mul_iff_of_pos_left k).mp (by grind),
    (mul_le_mul_iff_of_pos_left y).mp ?_⟩
  rw [show 2*K*(K⁻¹*t)=2*(K*(K⁻¹*t)) by grind,f,
    show 2*K*((1+2*t)*s)=2*K*s*(1+2*t) by grind,d]
  grind

theorem offsetCap (k : 0<K) (_i : 0≤t) (h : 1≤2*K*t)
    (v : y=1+t*x) (p : 0≤x) : K⁻¹*x≤2*y := by
  have g := mul_le_mul_of_nonneg_right h p
  apply (mul_le_mul_iff_of_pos_left k).mp
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)]
  rw [v]; grind

theorem Physical.disk (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hc : CompleteUnit R) (k : 0<K) (hr : 0<r) (w : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3)
    (l : 0≤t) (q : t≤9*(K*r)) (y : 2^80≤A) (v : 1+2*t≤A^2) :
    K⁻¹*(P (K⁻¹*t)).v≤A^10 ∧ (T (K⁻¹*t)).S.v≤A^9 ∧
    (High.via (T₁ (K⁻¹*t)) (T₂ (K⁻¹*t))).v≤A^18 ∧
    (High.both (T₁ (K⁻¹*t)) (T₂ (K⁻¹*t))).v≤A^18 := by
  obtain ⟨s,hs,u,e₀,a,g,i⟩ := budgets k w l q
  have z := p₀.through hc hr hs u e₀ j a g (by grind) i
  have d := p₀.split hc hr hs u e₀ j a g (by grind) i
  have δ : 2≤A := by grind
  have f : 2^68*(1+2*t)^4≤A^9 := by
    have h := Count.product (show (0:R)≤2^68 by grind)
      (High.pow_nn (show 0≤1+2*t by grind) 4) (show 2^68≤A by grind)
      (Moments.pow_le (show 0<1+2*t by grind) v 4)
    rw [Moments.pow_mul_exp] at h
    change _≤A*A^8 at h
    rw [show A^9=A*A^8 by grind]; exact h
  have b₀ := DiskProof.powWeak (mul_nonneg (show (0:R)≤2^68 by grind)
    (High.pow_nn (show 0≤1+2*t by grind) 4)) f 2
  rw [Moments.pow_mul_exp] at b₀
  refine ⟨?_,le_trans z.2 f,le_trans d.1 b₀,le_trans d.2 b₀⟩
  by_cases x : 2*K*(K⁻¹*t)≤1
  · have h := (p₀.seed hc k a x).offset.2
    have := High.pow_mono (show 1≤A by grind) (show 1≤10 by omega)
    grind
  have p : 0<K⁻¹*t := by
    by_cases y : K⁻¹*t=0
    · rw [y] at x; grind
    grind
  have h := combine hc p₀.solution.1.lengths.2.2.1 p₀.first p₀.second p₀.path p
  have b := (p₀.law _ p)
  have c := offsetCap k a (by grind) (h.1.trans b.2.1) (le_of_lt b.1)
  have := mul_le_mul_of_nonneg_left δ (High.pow_nn (show 0≤A by grind) 9)
  rw [Semiring.pow_succ]
  grind

#print axioms Physical.disk

end Prism
